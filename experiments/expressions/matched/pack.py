"""Mechanical Lean alternative. Give each segment its endpoint premises once."""
from pathlib import Path
import sys

stage = Path(sys.argv[1])
roles = dict(p="xy", q="yz", r="zx", s="yy", t="yy")
scope = Path("lean/starter").read_text().split("def v ")[0].replace("Candidate", "Bundled")
helpers = """structure Edge (Ξ : List (Declaration V)) (Γ A x y p : Expression V) where
  source : Derives Ξ (.has (.tm Γ A) x)
  target : Derives Ξ (.has (.tm Γ A) y)
  proof : Derives Ξ (.has (.tm Γ (identity A x y)) p)

def carry (hB : Derives Ξ (.has (.ty (extend Γ A)) B)) (a : Edge Ξ Γ A x y p)
    (h : Derives Ξ (.has (.tm Γ (subTy B (sectionSub Γ A x))) u)) :=
  hB.transport a.source a.target a.proof h

def twice (hB : Derives Ξ (.has (.ty (extend Γ A)) B)) (a : Edge Ξ Γ A x y p)
    (b : Edge Ξ Γ A y z q)
    (h : Derives Ξ (.has (.tm Γ (subTy B (sectionSub Γ A x))) u)) :=
  carry hB b (carry hB a h)

"""
signature = Path("lean.sig").read_text().strip() + " :=\n"
lets = "".join(f"  let e{k} : Edge Ξ Γ A {a} {b} {k} := ⟨h{a}, h{b}, h{k}⟩\n"
               for k, (a, b) in roles.items())
term = "hu"
for step in (stage / "path").read_text().split():
    head = "carry" if len(step) == 1 else "twice"
    term = f"({head} hB {' '.join('e'+s for s in step)} {term})"
for name, part in zip(("helpers","lets","term"), (helpers,lets,term)):
    (stage / name).write_text(part)
(stage / "Bundled.lean").write_text(scope + helpers + signature + lets + "  " + term +
    "\nend\nend Bundled\n")
(stage / "BundleCheck.lean").write_text("import Gold\nimport Bundled\n"
    "theorem exact_bundle : @Bundled.goal = @Gold.goal := rfl\n")
