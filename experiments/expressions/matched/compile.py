"""Build an ordinary reference by expanding every operation from source order."""
from pathlib import Path
import sys

ends = dict(p="xy", q="yz", r="zx", s="yy", t="yy")
root = Path(__file__).resolve().parent
stage = Path(sys.argv[1])
walk = (stage / "path").read_text().split()
expr, here, calls = "hu", "x", 0
for group in walk:
    if len(group) not in (1, 2):
        sys.exit("provide one or two paths")
    for edge in group:
        a, b = ends[edge]
        if here != a:
            sys.exit("disconnected walk")
        here = b
        expr = f"(hB.transport h{a} h{b} h{edge} {expr})"
    calls += len(group) - 1
if here != "x" or not calls:
    sys.exit("expected a cycle and an earlier call")
starter = (root / "lean/starter").read_text().split("def v ")[0]
code = starter.replace("Candidate", "Gold") + (root / "lean.sig").read_text()
(stage / "Gold.lean").write_text(code + " :=\n  " + expr + "\nend\nend Gold\n")
(stage / "uses").write_text(str(calls))
