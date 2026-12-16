"""Translate the line-oriented identity and transport fragment into open judgments."""
from pathlib import Path
import re
import sys


def require(ok, note):
    if not ok:
        raise ValueError(note)


def tokens(line):
    return re.findall(r":=|[a-zA-Z][a-zA-Z0-9]*|[^\s]", line)


def group(line):
    stack = [[]]
    for t in tokens(line):
        if t in ("(", "{"):
            stack.append([t])
        elif t in (")", "}"):
            require(len(stack) > 1, "extra delimiter")
            part = stack.pop()
            require(part[0] + t in ("()", "{}"), "delimiter mismatch")
            stack[-1].append(part + [t])
        else:
            stack[-1].append(t)
    require(len(stack) == 1, "unfinished binder or call")
    return stack[0]


def name(x):
    require(isinstance(x, str) and re.fullmatch("[a-zA-Z][a-zA-Z0-9]*", x),
            "expected a name")
    return x


def equation(lines, agda):
    if agda:
        sig, clause = lines
        require(len(sig) >= 3 and sig[1] == ":" and clause and clause[0] == sig[0],
                "expected a named signature and matching clause")
        sig = sig[2:]
        binders = []
        while len(sig) > 1 and sig[1] == "→":
            binders.append(sig[0])
            sig = sig[2:]
        at = clause.index("=")
        if len(sig) > 3 and sig[-2] == "≡":
            sig = [["(", *sig[:-2], ")"], *sig[-2:]]
        return name(clause[0]), binders, sig, clause[1:at], clause[at+1:]
    line, = lines
    require(len(line) >= 2 and line[0] == "def", "expected def")
    pos, end = line.index(":"), line.index(":=")
    return name(line[1]), line[2:pos], line[pos+1:end], None, line[end+1:]


def equality(x, y, agda):
    return [x, "≡", y] if agda else ["Id", x, y]


def elaborate(entry, agda, earlier):
    label, binders, target, pattern, rhs = entry
    if pattern is not None and pattern.count("refl") > 1:
        raise ValueError("multiple matches need nested motives and conversion evidence")
    if "∙" in str(target):
        raise ValueError("path composition and nested elimination need a separate derivation")
    if "Σ" in str((target, rhs)):
        raise ValueError("dependent sums need formation and introduction evidence")
    known = {"A", "B", "Set", "Type", "Id", "refl", "transport", *earlier}
    require(label not in known, "declaration name already in use")
    names, explicit, premises = [], [], []
    points, edges, family = [], {}, None
    motive = base = value = None
    for part in binders:
        require(isinstance(part, list), "expected a binder")
        i = part.index(":")
        ty = part[i+1:-1]
        hidden = part[0] == "{"
        require(i > 1, "empty binder")
        for raw in part[1:i]:
            arg = name(raw)
            require(arg not in known and arg not in names, "ambiguous binder")
            ref = f"h{len(names)}"
            if not hidden:
                explicit.append(arg)
            if ty == ["A"]:
                require(hidden or len(binders) == 1, "expected implicit endpoint")
                points.append(arg)
                kind = ".tm Γ A"
            elif hidden or not points:
                raise ValueError("expected endpoint")
            elif ty[:1] == ["B"]:
                require(len(ty) == 2 and ty[1] in points and not value,
                        "expected one input in a named fiber")
                value, family = arg, ty[1]
                kind = f".tm Γ (subTy B (sectionSub Γ A e{names.index(family)}))"
            elif isinstance(ty[0], list):
                require(ty[0][0] == "(", "expected a motive binder")
                y = name(ty[0][1])
                require(y not in names and y not in known and y != arg and not motive
                        and len(points) == 1 and ty == [["(", y, ":", "A", ")"], "→",
                        *equality(points[0], y, agda), "→", "Set" if agda else "Type", "b"],
                        "expected a motive with a varying endpoint")
                motive = arg
                kind = ".ty (path A e0)"
            elif motive and ty == [motive, points[0], "refl"] and not base:
                base = arg
                kind = ".tm Γ (subTy e1 (root A e0))"
            else:
                ends = [(x, y) for x in points for y in points if ty == equality(x, y, agda)]
                require(len(ends) == 1, "expected object identity between endpoints")
                a, b = edges[arg] = ends[0]
                kind = f".tm Γ (identity A e{names.index(a)} e{names.index(b)})"
            premises.append(f"({ref} : Derives Ξ (.has ({kind}) e{len(names)}))")
            names.append(arg)
    def proof(n):
        return f"h{names.index(n)}"

    code = f"decl{len(earlier)}"
    contract = None
    if motive and edges:
        require(len(names) == 5 and names[:3] == [points[0], motive, base]
                and len(points) == 2 and edges.get(names[4]) == tuple(points)
                and target == [motive, points[1], names[4]], "expected based J, no fixed-loop K")
        require(rhs == ([base] if agda else ["by", "cases", names[4], "exact", base]),
                "expected root case")
        explicit = [motive, base, "refl"]
        # The varying endpoint and path belong to the extended object context.
        names, premises = names[:3], premises[:3]
        body, contract = "h0.basedJ h1 h2", "J"
    elif motive:
        require(base and names == [points[0], motive, base] and rhs == ["refl"]
                and any(target == equality(["(", k, motive, base, "refl", ")"], base, agda)
                        and shape == "J" for k, (_, shape) in earlier.items()),
                "expected a previous based eliminator at refl")
        called = target[0 if agda else 1][1]
        body = f"Dialect.rootProof h0 h1 h2 ({earlier[called][0]} h0 h1 h2)"
    elif value:
        if pattern and "refl" in pattern:
            raise ValueError("only based J supports matching, no fixed-loop K")
        def infer(term):
            if term == [value]:
                return family, proof(value)
            if len(term) == 1 and isinstance(term[0], list) and term[0][0] == "(":
                return infer(term[0][1:-1])
            require(len(term) >= 2, "expected transport or earlier call")
            head = name(term[0])
            if head == "transport":
                require(len(term) == 4 and term[1] == "B" and name(term[2]) in edges,
                        "expected transport B path argument")
                a, b = edges[term[2]]
                got, inner = infer([term[3]])
                require(got == a, f"expected B {a}, got B {got}")
                return b, f"(hB.transport {proof(a)} {proof(b)} {proof(term[2])} {inner})"
            require(head in earlier, f"unknown call {head}")
            fn, shape = earlier[head]
            require(isinstance(shape, tuple), "expected a fiber map")
            params, paths, start, finish = shape
            require(len(term) == len(paths)+2, "expected all path arguments and input")
            subst, args = {}, []
            for formal, actual in zip(paths, term[1:-1]):
                require(name(actual) in edges, "expected path argument")
                for x, y in zip(formal, edges[actual]):
                    require(subst.setdefault(x, y) == y, "expected composable paths")
                args.append(proof(actual))
            got, inner = infer([term[-1]])
            require(subst.setdefault(start, got) == got and set(params) == set(subst),
                    "expected matching and determined endpoints")
            actuals = [proof(subst[n]) for n in params] + args + [inner]
            return subst[finish], f"({fn} hB {' '.join(actuals)})"

        require(names == points + list(edges) + [value], "expected points, paths, then input")
        end, body = infer(rhs)
        require(target == ["B", end], f"expected {target}, got B {end}")
        contract = points, list(edges.values()), family, end
        premises.insert(0, "(hB : Derives Ξ (.has (.ty (extend Γ A)) B))")
    else:
        require(names == points == rhs and len(points) == 1 and target == ["A"]
                and explicit == names, "expected point identity")
        body = "h0"
    require(pattern is None or pattern == explicit, "expected matching clause arguments")
    print(label, "→", code, body)
    earlier[label] = code, contract
    params = " ".join(f"e{i}" for i in range(len(names)))
    return f"def {code} {{{params} : Expression V}}\n    " + "\n    ".join(premises) + f" :=\n  {body}\n"


def translate(source):
    agda = source.suffix == ".alike"
    require(agda or source.suffix == ".slean", "expected .alike or .slean")
    header = (["variable a b : Level", "variable A : Set a", "variable B : A → Set b"]
              if agda else ["universe a b", "variable {A : Type a} {B : A → Type b}"])
    lines = source.read_text().splitlines()
    require(list(map(tokens, lines[:len(header)])) == list(map(tokens, header)),
            "expected the two-level family header")
    out = ["""import Root

namespace Surface
open SquareKit SquareKit.Internal.DependentJudgments.Contextual
open SquareKit.Internal.DependentJudgments.Contextual.Reference
noncomputable section
variable {V : Type} {Ξ : List (Declaration V)} {Γ A B : Expression V}
"""]
    step = 2 if agda else 1
    earlier = {}
    for i in range(len(header), len(lines), step):
        try:
            entry = equation(list(map(group, lines[i:i+step])), agda)
            out.append(elaborate(entry, agda, earlier))
        except (ValueError, IndexError, TypeError) as error:
            raise ValueError(f"{source}:{i+1}: {error}") from error
    require(earlier, "empty file")
    return "\n".join(out + ["end\nend Surface\n"])


if __name__ == "__main__":
    try:
        script, source, out = sys.argv
        Path(out).write_text(translate(Path(source)))
    except ValueError as error:
        sys.exit(str(error))
