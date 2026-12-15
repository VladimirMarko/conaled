from pathlib import Path
import sys

base = Path(sys.argv[1]).read_text()
for n in map(int,sys.argv[2:]):
    lines = ["(def alias () Term xref)", "(def twin () Term xref)",
             "(def row0 () Term (cat Letter alias twin))"]
    for i in range(n):
        lines.append(f"(def row{i+1} () Term (cat Letter row{i} row{i}))")
    lines.extend(["(def inner () (Expr (More Letter)) (cat (More Letter) t (outer Letter alias)))",
                  "(def reuse () (Expr (More (More Letter))) (cat (More (More Letter)) u (outer (More Letter) inner)))",
                  f"(def example () Term (local Letter row{n} (local (More Letter) inner reuse)))"])
    Path(f"trial{n}.forms").write_text("\n".join("\n".join(lines) if s.startswith("(def example ") else s
                                        for s in base.splitlines()) + "\n")

for label, right in [("other", "alias"), ("trial0", "twin")]:
    source = Path("trial0.forms").read_text().replace("cat Letter alias twin", f"cat Letter alias {right}")
    Path(f"{label}.forms").write_text(source)
    Path(f"{label}Edit.forms").write_text(source.replace("twin () Term xref", "twin () Term yref"))
