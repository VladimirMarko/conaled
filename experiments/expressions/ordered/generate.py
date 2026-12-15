"""Replace only the example in the ordinary law client."""
from pathlib import Path
import sys

base = Path(sys.argv[1]).read_text()


def write(label, lines):
    Path(f"{label}.forms").write_text("\n".join(
        "\n".join(lines) if s.startswith("(def example ") else s
        for s in base.splitlines()) + "\n")


for n in map(int, sys.argv[2:]):
    for tag, args in [("open", "t (outer Letter yref)"), ("swap", "(outer Letter yref) t")]:
        lines = [f"(def row0 () (Expr (More Letter)) (cat (More Letter) {args}))"]
        for i in range(n):
            lines.append(f"(def row{i+1} () (Expr (More Letter)) (cat (More Letter) row{i} row{i}))")
        lines.append(f"(def example () Term (local Letter xref row{n}))")
        write(f"{tag}{n}", lines)


for named in (False, True):
    lines = ["(def row0 () (Expr (More Letter)) (cat (More Letter) t t))"]
    for i in range(6):
        call = f"(local Letter xref row{i})"
        if named:
            lines.append(f"(def common{i} () Term {call})")
            call = f"common{i}"
        lines.append(f"(def row{i+1} () (Expr (More Letter)) (cat (More Letter) t (outer Letter {call})))")
    lines.append("(def example () Term (local Letter xref row6))")
    write("named" if named else "inline", lines)


def nest(scope, seed, depth):
    if not depth:
        return seed
    body = nest(f"(More {scope})", f"(here {scope})", depth - 1)
    return f"(local {scope} {seed} {body})"


write("nested", [f"(def example () Term {nest('Letter', 'xref', 6)})"])
write("aliases", ["(def alias () Term xref)", "(def twin () Term xref)",
                  "(def example () Term (cat Letter alias twin))"])
