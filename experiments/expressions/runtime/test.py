"""Run in lake env, with one fresh evidence directory per trial."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

from cases import policies, replies, emitted
from variants import variants


HERE = Path(__file__).resolve().parent
OUT = Path(sys.argv[1]).resolve()
NATIVE = ("WordVM", "Program", "Supplier", "Invoke")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(root, tag, args, success=True):
    t = time.monotonic()
    p = subprocess.run(args, cwd=root, capture_output=True,
                       env={**os.environ, "LEAN_PATH":os.pathsep.join((str(root), str(OUT/"reference"), os.environ["LEAN_PATH"]))})
    elapsed = time.monotonic() - t
    (root / (tag + ".out")).write_bytes(p.stdout)
    (root / (tag + ".err")).write_bytes(p.stderr)
    with (root / "commands.jsonl").open("a") as f:
        print(json.dumps([args, p.returncode, elapsed]), file=f)
    if success and p.returncode:
        sys.exit(f"{root} {tag} failed: {(p.stdout+p.stderr)[-900:]!r}")
    return p.returncode, p.stdout, p.stderr


def compile_module(root, name, native=False):
    args = ["lean", "-j1", "-EhasSorry", "-o", name+".olean"]
    if native:
        args.extend(["-c", name+".c"])
    run(root, name, [*args, name+".lean"])
    if native:
        run(root, name+"-object", ["leanc", "-c", name+".c", "-o", name+".o"])


def test(root, label, source, template):
    root.mkdir()
    for m in ("WordVM", "Program", "Invoke", "Inspect", "Contract"):
        shutil.copyfile(HERE / (m+".lean"), root / (m+".lean"))
    (root / "Supplier.lean").write_text(source)
    for m in NATIVE:
        compile_module(root, m, native=True)
    for m in ("Bridge", "ExportCode", "Exact"):
        shutil.copyfile(HERE / (m+".lean"), root / (m+".lean"))
        compile_module(root, m)
    compile_module(root, "Contract")
    compile_module(root, "Inspect")
    facts = [line.split(maxsplit=3) for line in (root / "Inspect.out").read_text().splitlines()]
    decision = policies(template, (root / "Supplier.lean").read_text(), facts)
    if decision != (label == "plain", label in {"plain", "harmless"}):
        sys.exit(f"policy mismatch {label}: {decision}")
    evidence = emitted(label, (root / "Supplier.c").read_text())
    (root / "call.txt").write_text(evidence)
    run(root, "link", ["leanc", *(m+".o" for m in NATIVE), "-o", "scoped"])
    install = root / "bin"
    install.mkdir()
    exe = install / "scoped"
    shutil.copy2(root / "scoped", exe)
    h = digest(exe)
    if h != digest(root / "scoped"):
        sys.exit("installation mismatch")
    run(root, "libraries", ["ldd", str(exe)])
    for i, (args, status, stdout, stderr) in enumerate(replies(label)):
        if digest(exe) != h:
            sys.exit("executable changed")
        got = run(root, f"native-{i}", [str(exe), *args], False)
        if got != (status, stdout, stderr):
            sys.exit(f"{label} {i}: {got!r}")
        if i in (0,1):
            got = run(root, f"lean-{i}", ["lean", "-j1", "-EhasSorry", "--run", "Invoke.lean", *args], False)
            if label == "external":
                if not got[0] or b"WordVM.keep" not in got[1]+got[2]:
                    sys.exit("expected unavailable interpreter symbol")
            elif got != (status, stdout, stderr):
                sys.exit(f"{label} Lean {i}: {got!r}")
    files = [p for p in root.iterdir() if p.suffix in (".lean", ".olean", ".o", ".c")]
    records = {str(p.relative_to(root)):digest(p) for p in [*files, exe]}
    (root / "hashes.json").write_text(json.dumps(records, indent=2))
    print(label, decision, exe.stat().st_size, flush=True)


def change_code():
    root = OUT / "different"
    root.mkdir()
    for name in ("WordVM", "Program", "Bridge", "ExportCode", "Exact"):
        shutil.copyfile(HERE / (name+".lean"), root / (name+".lean"))
    program = root / "Program.lean"
    program.write_text(program.read_text().replace("Instruction.dup", "Instruction.unit", 1))
    for m in ("WordVM", "Program", "Bridge", "ExportCode"):
        compile_module(root, m)
    code, stdout, stderr = run(root, "different", ["lean", "-EhasSorry", "-j1", "Exact.lean"], False)
    if not code or b"rfl" not in stdout + stderr:
        sys.exit("failed to distinguish a changed instruction list")


def instance_trial(label, provider_import, attribute, chosen, logical, actual):
    """Compare elaboration with code replacement in separate clean builds."""
    root = OUT / label
    root.mkdir()
    (root / "Tone.lean").write_text(f"""class Tone where
  value : String
instance soft : Tone where
  value := "soft"
def overrideAct [Tone] (_ : String) : String := "loud"
{attribute}def act [Tone] (_ : String) : String := Tone.value
""")
    (root / "Other.lean").write_text("""import Tone
instance (priority := high) loud : Tone where
  value := "loud"
""")
    (root / "Provider.lean").write_text(
        f"import {provider_import}\ndef selected (x : String) := act x\n")
    (root / "Caller.lean").write_text("""import Provider
import Other
def main : IO Unit := IO.println (selected "x")
""")
    (root / "Choice.lean").write_text(f"""import Lean
import Caller
open Lean
theorem chosenValue : selected "x" = "{logical}" := rfl
run_cmd do
  let env ← getEnv
  let some (.defnInfo d) := env.find? ``selected | throwError "missing selected"
  let .lam _ _ body _ := d.value | throwError "missing lambda"
  unless body.isAppOfArity ``act 2 && body.getAppArgs[0]!.isConstOf `{chosen} do
    throwError "unexpected call"
  let impl := Compiler.getImplementedBy? env ``act
  IO.println s!"{{body.getAppArgs[0]!.constName!}} {{impl.getD .anonymous}}"
""")
    modules = ("Tone", "Other", "Provider", "Caller")
    for name in modules:
        compile_module(root, name, native=True)
    compile_module(root, "Choice")
    impl = "overrideAct" if attribute else "[anonymous]"
    if (root / "Choice.out").read_text().strip() != f"{chosen} {impl}":
        sys.exit(f"{label}: unexpected instance or override")
    run(root, "link", ["leanc", *(m+".o" for m in modules), "-o", "caller"])
    for tag, cmd in (("lean", ["lean", "-j1", "-EhasSorry", "--run", "Caller.lean"]),
                     ("native", [str(root/"caller")])):
        if run(root, tag, cmd) != (0, (actual+"\n").encode(), b""):
            sys.exit(f"{label}: unexpected {tag} result")
    print(label, chosen, impl, logical, actual, flush=True)


change_code()
plain = (HERE / "Supplier.lean").read_text()
for label, source in variants(plain):
    test(OUT / label, label, source, plain)
if (OUT / "dormant/Inspect.out").read_bytes() != (OUT / "local/Inspect.out").read_bytes():
    sys.exit("local rewrite visible")

instance_trial("sibling", "Tone", "", "soft", "soft", "soft")
instance_trial("direct", "Other", "", "loud", "loud", "loud")
instance_trial("override", "Tone", "@[implemented_by overrideAct] ", "soft", "soft", "loud")
