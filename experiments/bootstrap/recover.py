"""Conventional recovery of a small controller and compiler from retained sources."""
from pathlib import Path
import json
import os
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
DRILL = ROOT / "experiments/bootstrap"


def measure(lean, env, work, mode, expected_exit):
    """Observe an independent fixture execution before using the rebuilt adapter."""
    data = b"blue stamp\n"
    reference = work / ("reference-" + mode)
    reference.mkdir()
    captured = reference / "captured"
    captured.write_bytes(data)
    child = work / "child.py"
    observed = subprocess.run(
        [sys.executable, "-I", child, mode, captured, reference / "output", reference / "executions"],
        cwd=work, env=env, timeout=20)
    if observed.returncode != expected_exit or (reference / "output").read_bytes() != data:
        sys.exit(f"Unexpected reference observation for {mode}")

    trial = work / mode
    trial.mkdir()
    live = trial / "input"
    live.write_bytes(data)
    evidence = trial / "evidence"
    result = subprocess.run(
        [lean, "-EhasSorry", "--run", "Main.lean", trial, live, evidence, mode, "none", child],
        env=env, cwd=work, timeout=30, stdout=subprocess.PIPE, text=True)
    (trial / "receipt.json").write_text(result.stdout)
    receipt = json.loads(result.stdout)
    success = observed.returncode == 0
    expected = dict(completion=f"exit:{observed.returncode}", output_complete=True,
                    cleanup="confirmed", publication="confirmed", success=success,
                    captured_bytes=list(data), output_bytes=list(data))
    if (result.returncode != (0 if success else 1) or
            any(receipt[k] != v for k, v in expected.items()) or
            (trial / "executions").read_text() != "attempt\n" or
            (trial / "output").read_bytes() != data or not evidence.is_file()):
        sys.exit(f"Controller disagrees with reference for {mode}: {receipt}")
    print(f"{mode}: exit {observed.returncode}, accepted {success}", flush=True)


def main():
    lean, packages, work = (Path(arg).resolve() for arg in sys.argv[1:])
    work.mkdir(mode=0o700)
    modules = (DRILL / "modules.txt").read_text().splitlines()
    for module in modules:
        path = Path(module.replace(".", "/") + ".lean")
        if not (ROOT / path).is_file():
            sys.exit(f"Missing source {path}")
        (work / path).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / path, work / path)

    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    libraries = [packages / p["name"] / ".lake/build/lib/lean"
                 for p in reversed(manifest["packages"])]
    paths = [str(work), *map(str, libraries)]
    if any(os.pathsep in path for path in paths):
        sys.exit("Invalid Lean search path entry")
    env = {"LEAN_PATH": os.pathsep.join(paths), "PATH": str(Path(sys.executable).parent)}

    pin = (ROOT / "lean-toolchain").read_text().strip()
    version = subprocess.check_output([lean, "--version"], cwd=work, env=env,
                                      text=True, timeout=10)
    release = pin.removeprefix("leanprover/lean4:v")
    if release == pin or not version.startswith(f"Lean (version {release},"):
        sys.exit(f"unexpected Lean version for {pin}: {version}")

    def run(*args):
        subprocess.run([lean, "-EhasSorry", *args], cwd=work, env=env,
                       check=True, timeout=90)

    for module in modules:
        base = module.replace(".", "/")
        run("-o", base + ".olean", base + ".lean")

    shutil.copyfile(DRILL / "modules.txt", work / "modules.txt")
    imports = "".join(f"import {module}\n" for module in modules)
    (work / "Reference.lean").write_text(imports + (DRILL / "Reference.lean").read_text())
    run("Reference.lean")

    for name in ["child.py", "Main.lean"]:
        shutil.copyfile(ROOT / "experiments/measurement-attempt" / name, work / name)
    measure(lean, env, work, "success", 0)
    measure(lean, env, work, "nonzero", 7)
    shutil.copyfile(DRILL / "Stamps.lean", work / "Stamps.lean")
    run("--run", "Stamps.lean")


if __name__ == "__main__":
    main()
