"""Translate author expressions to inspectable Lean declarations and check them."""
import argparse
from pathlib import Path
import re
import subprocess
import sys


def forms(text, *, word="[a-zA-Z][a-zA-Z0-9]*"):
    stack = []
    for line, row in enumerate(text.splitlines(), 1):
        for token in re.findall(r"[()]|[^\s()]+", row):
            if token == "(":
                stack.append((line, []))
                continue
            if token == ")":
                if not stack:
                    raise ValueError(f"line {line}: unmatched )")
                start, token = stack.pop()
                if not stack:
                    yield start, token
                    continue
            elif not re.fullmatch(word, token):
                raise ValueError(f"line {line}: invalid word {token!r}")
            if not stack:
                raise ValueError(f"line {line}: expected (")
            stack[-1][1].append(token)
    if stack:
        raise ValueError(f"line {stack[-1][0]}: unclosed form")


def fresh(name, env):
    if not isinstance(name, str) or name in ("fn", "all", "compute"):
        raise ValueError("expected an identifier")
    if name in env:
        raise ValueError(f"duplicate name {name}")
    return "user_" + name


def mentions(name, expr):
    if isinstance(expr, str):
        return expr == name
    return any(mentions(name, child) for child in expr)


def bind(parameters, env, codomain=None):
    if not isinstance(parameters, list):
        raise ValueError("expected parameter list")
    local = env.copy()
    args = []
    for i, entry in enumerate(parameters):
        match entry:
            case [name, ty]:
                var = fresh(name, local)
                # A quantifier can name a variable used by a later parameter type.
                unused = codomain is not None and not mentions(name, [parameters[i+1:], codomain])
                args.append(f"({'_' if unused else var} : {term(ty, local)})")
                local[name] = var
            case _:
                raise ValueError("expected (name type)")
    return " ".join(args), local


def term(expr, env):
    match expr:
        case str():
            if expr not in env:
                raise ValueError(f"unknown name {expr}")
            return env[expr]
        case ["fn" | "all" as tag, params, body]:
            args, local = bind(params, env, body if tag == "all" else None)
            if not args:
                raise ValueError("missing binder")
            prefix = f"fun {args} =>" if tag == "fn" else f"∀ {args},"
            return f"({prefix} {term(body, local)})"
        case [_, _, *_]:
            return "(" + " ".join(term(item, env) for item in expr) + ")"
        case _:
            raise ValueError("expected name, binder or application")


def translate(raw):
    return ("import Examples.ExpressionLibrary\n" + declarations(
        raw, "AuthorText", forms(raw.decode()), {})).encode()


def declarations(raw, namespace, entries, env, *, has_entry=False):
    lines = ["set_option autoImplicit false", f"namespace {namespace}",
             f'def sourceHex : String := "{raw.hex()}"']
    count = 0
    for line, form in entries:
        try:
            match form:
                case ["use", *names] if names:
                    for name in names:
                        fresh(name, env)
                        env[name] = f"_root_.SquareKit.Author.«{name}»"
                        lines.append(f"#check @{env[name]}")
                case ["def" | "prove" as tag, name, params, result, body]:
                    user = fresh(name, env)
                    args, local = bind(params, env)
                    ty = term(result, local)
                    kind = "def" if tag == "def" else "theorem"
                    if tag == "prove" and body == "compute" and not args:
                        value = "by decide +kernel"
                    else:
                        value = term(body, local)
                    lines.extend([f"-- source line {line}", f"{kind} {user} {args} : {ty} :=",
                                  "  " + value, f"#print {user}", f"#print axioms {user}"])
                    env[name] = user
                    count += 1
                case _:
                    raise ValueError("expected use, def or prove")
        except ValueError as e:
            raise ValueError(f"line {line}: {e}") from e
    if not count and not has_entry:
        raise ValueError("line 1: no declarations")
    return "\n".join(lines) + f"\nend {namespace}\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["emit", "check", "replay"])
    parser.add_argument("source", type=Path)
    parser.add_argument("target", type=Path, nargs="?")
    parser.add_argument("--explicit", action="store_true",
                        help="show implicit arguments and inserted conversions during checking")
    args = parser.parse_args()
    if args.explicit and args.mode == "emit":
        parser.error("--explicit applies to check or replay")
    if bool(args.target) != (args.mode == "replay"):
        parser.error("only replay needs a target file")
    try:
        output = translate(args.source.read_bytes())
        if args.mode == "emit":
            sys.stdout.buffer.write(output)
            return 0
        if args.target and args.target.read_bytes() != output:
            raise ValueError("stale translation")
        cmd = ["lake", "env", "lean", "-EhasSorry", "-j1", "--stdin"]
        if args.explicit:
            cmd.append("-Dpp.explicit=true")
        return subprocess.run(cmd, input=output).returncode
    except (ValueError, OSError, RecursionError) as e:
        print(e, file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
