"""Expand selected introduction proofs into ordinary forms from the repository root."""
import argparse
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[4] / "scripts"))
from forms import forms, fresh


def show(expr):
    return expr if isinstance(expr, str) else "(" + " ".join(map(show, expr)) + ")"


def parse_plan(text):
    entries = iter(forms(text))
    match next(entries, None):
        case _, ["claims", str(carrier), str(predicate)]:
            fresh(carrier, ())
            fresh(predicate, ())
        case _:
            raise ValueError("expected (claims type predicate)")
    rules = {}
    for line, entry in entries:
        match entry:
            case ["rule", str(head), str(intro), *kinds] if all(
                    k in ("atom", "child") for k in kinds):
                fresh(head, rules)
                fresh(intro, ())
                rules[head] = intro, kinds
            case _:
                raise ValueError(f"line {line}: expected rule with atom or child positions")
    return carrier, predicate, rules


def justify(expr, rules, known):
    if isinstance(expr, str) and expr in known:
        return expr + "Proof"
    if not expr or isinstance(expr[0], list):
        raise ValueError("expected a constructor application")
    head, *args = [expr] if isinstance(expr, str) else expr
    if head not in rules:
        raise ValueError(f"no rule for {head}")
    intro, kinds = rules[head]
    if len(kinds) != len(args):
        raise ValueError(f"wrong arity for {head}")
    if isinstance(expr, list) and not args:
        raise ValueError(f"write {head} as an atom")
    premises = [justify(x, rules, known) for x, k in zip(args, kinds)
                if k == "child"]
    return [intro, *args, *premises] if args else intro


def expand(plan, program):
    carrier, predicate, rules = parse_plan(plan)
    known = set()
    used = {carrier, predicate, *rules, *(intro for intro, _ in rules.values())}
    for line, decl in forms(program):
        match decl:
            case ["def", str(name), [], ty, expr] if ty == carrier:
                fresh(name, ())
                if name in used or name + "Proof" in used:
                    raise ValueError(f"line {line}: name collision for {name}")
                try:
                    proof = show(justify(expr, rules, known))
                except ValueError as exc:
                    raise ValueError(f"line {line}: {exc}") from exc
                yield show(decl)
                yield f"(prove {name}Proof () ({predicate} {name}) {proof})"
                known.add(name)
                used.update((name, name + "Proof"))
            case _:
                raise ValueError(f"line {line}: expected a closed {carrier} definition")
    if not known:
        raise ValueError("missing program")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("plan", type=Path)
    parser.add_argument("program", type=Path)
    args = parser.parse_args()
    try:
        print("\n".join(expand(args.plan.read_text(), args.program.read_text())))
    except (OSError, ValueError, RecursionError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
