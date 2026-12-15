"""Cross-check drafts before paying once per distinct choice of arguments."""
from pathlib import Path
import subprocess
import sys
from time import perf_counter

import forms

out = Path(sys.argv[1])
cases = out / "cases"
transfer = Path(__file__).with_name("transfer")


def run(source, *args, errors=()):
    start = perf_counter()
    p = subprocess.run([sys.executable, out/"support/omit.py", source, *args],
                       text=True, capture_output=True)
    print(source.name, f"{perf_counter()-start:.3f}s", flush=True)
    if errors:
        if source.name == "altered.forms" and "join argument" in p.stderr:
            raise RuntimeError("spurious outer repair")
        print(p.stderr, end="")
        if p.returncode != 1 or not all(fragment in p.stderr for fragment in errors):
            raise RuntimeError(f"unexpected result for {source}")
    elif p.returncode:
        raise RuntimeError(p.stderr)
    return p.stdout


def offer(src, name, ref, errors=()):
    target = out/name
    print(run(src, "--offer", target, "--reference", ref, errors=errors), end="")
    ordinary = forms.translate((target/"expanded.forms").read_bytes())
    if ordinary != (target/"ordinary/Project.lean").read_bytes():
        raise RuntimeError("ordinary replay drift")


for label in ("cancel", "induction", "loose", "change", "recover"):
    ref = cases/(label+".forms")
    guessed = (cases/(label+"-guess.forms")).read_text()
    for mode in (["via", "pos", "select"] if label == "loose" else ["via", "pos", "select", "shared"]):
        if run(cases/(label+"-"+mode+".forms")) != guessed:
            raise RuntimeError(f"{label} {mode} draft mismatch")
    errors = ("join argument 2", "join argument 4", "afterMap") if label == "loose" else ()
    offer(cases/(label+"-via.forms"), label, ref, errors)
    if not errors:
        wrapper = cases/(label+"-wrapper.forms")
        offer(wrapper, label+"-wrapper", wrapper)

draft = run(transfer/"guess.forms")
for mode in ("via", "pos"):
    if run(transfer/(mode+".forms")) != draft:
        raise RuntimeError(f"transfer {mode} draft mismatch")
reference = transfer/"ordinary.forms"
offer(transfer/"altered.forms", "changed", reference, ("18:14 meet argument 6", "(other t)", "(cb t)"))
offer(transfer/"via.forms", "repaired", reference)

regrouped = out/"regrouped.forms"
regrouped.write_text(reference.read_text().replace("(chain A (a t) (c t) (e t)", "((chain A (a t) (c t) (e t))"))
offer(transfer/"altered.forms", "nested", regrouped, ("18:14 meet argument 6", "(other t)", "(cb t)"))
offer(cases/"loose-select.forms", "individual", cases/"loose.forms",
      ("chain argument 2 (guess) selected (afterMap", "restore (v (w (forkOf X l m)))", "chain argument 4"))
assert run(cases/"mixed.forms") == (cases/"loose-guess.forms").read_text()
offer(cases/"mixed.forms", "mixed", cases/"loose.forms",
      ("chain argument 2 (guess) selected (afterMap", "restore (v (w (forkOf X l m)))", "chain argument 4"))
offer(cases/"point.forms", "point", cases/"point.forms")
