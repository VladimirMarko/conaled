"""Run the recovery command in a source-only tree, including failing controls."""
from pathlib import Path
import json
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
DRILL = Path("experiments/bootstrap")


def main():
    lean, packages = (Path(arg).resolve() for arg in sys.argv[1:])
    with tempfile.TemporaryDirectory(prefix="conaled recovery ") as tmp:
        root = Path(tmp)
        source = root / "source"
        for path in ["lean-toolchain", "lake-manifest.json", DRILL / "recover.py",
                     DRILL / "modules.txt", DRILL / "Reference.lean", "Applications/Interaction/Measurement.lean"]:
            (source / path).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / path, source / path)

        def attempt(name):
            return subprocess.run(
                [sys.executable, "-I", DRILL / "recover.py", lean, packages, root / name],
                cwd=source, env={"LEAN_PATH": str(ROOT / ".lake/build/lib/lean")},
                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=300)

        missing = attempt("missing")
        if missing.returncode == 0 or "SquareKit/RelationTransport.lean" not in missing.stdout:
            raise RuntimeError(missing.stdout)
        print("PASS missing prerequisite")

        inventory = source / DRILL / "modules.txt"
        inventory.write_text("Applications.Interaction.Measurement\n")
        pin = source / "lean-toolchain"
        pin.write_text("leanprover/lean4:v0.0.0\n")
        wrong = attempt("wrong version")
        if wrong.returncode == 0 or "unexpected Lean version" not in wrong.stdout:
            raise RuntimeError(f"Toolchain mismatch went undetected: {wrong.stdout}")
        shutil.copyfile(ROOT / "lean-toolchain", pin)
        print("PASS mismatched toolchain rejected")
        hidden = attempt("absent import")
        if hidden.returncode == 0 or "SquareKit" not in hidden.stdout:
            raise RuntimeError(f"Missing import went undetected: {hidden.stdout}")
        print("PASS absent import despite inherited project search path")

        inventory.write_text("SquareKit.RelationTransport\n")
        altered = Path("SquareKit/RelationTransport.lean")
        (source / altered).parent.mkdir()
        (source / altered).write_text((ROOT / altered).read_text() + "\naxiom unchecked : False\n")
        forbidden = attempt("forbidden")
        if forbidden.returncode == 0 or "forbidden axiom unchecked" not in forbidden.stdout:
            raise RuntimeError(f"Unexpected audit result: {forbidden.stdout}")
        print("PASS unused forbidden axiom rejected")

        shutil.copyfile(ROOT / DRILL / "modules.txt", inventory)
        paths = [Path(m.replace(".", "/") + ".lean") for m in inventory.read_text().splitlines()]
        pilot = Path("experiments/measurement-attempt")
        for path in [*paths, DRILL / "Stamps.lean", pilot / "Main.lean", pilot / "child.py"]:
            (source / path).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / path, source / path)
        clean = attempt("clean")
        print(clean.stdout)
        if clean.returncode or "Reference scan passed" not in clean.stdout:
            raise RuntimeError("recovery failed")
        stages = ["Reference scan passed", "success: exit 0", "nonzero: exit 7", "trial: some"]
        positions = [clean.stdout.index(label) for label in stages]
        if positions != sorted(positions):
            raise RuntimeError("Results should appear in recovery order")
        receipt = json.loads((root / "clean/success/receipt.json").read_text())
        if receipt["success"] is not True or receipt["completion"] != "exit:0":
            raise RuntimeError(receipt)
        print("PASS recovered controller accepted successful measurement")

        rejected = json.loads((root / "clean/nonzero/receipt.json").read_text())
        if rejected["success"] is not False or rejected["completion"] != "exit:7":
            raise RuntimeError(rejected)
        print("PASS recovered controller rejected nonzero exit despite complete output")

        for line in ["trial: some [true, false]", "unbound: none",
                     "repaired: some [false, false, false, false, false]"]:
            if line not in clean.stdout.splitlines():
                raise RuntimeError(f"Missing compiler result {line}")


if __name__ == "__main__":
    main()
