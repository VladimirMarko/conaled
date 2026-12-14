"""Linux. Run from the project root via lake env python3 after building the imports."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from measurement import Limits, run_attempt

DERIVE = Path("scripts/Derive.lean")
SOURCES = Path("experiments/interpretations")
THEORIES = Path("experiments/theory-files")
CHECK = re.compile(r"^type checking took ([\d.]+)(ms|s)$", re.MULTILINE)


def emit(*args):
    return subprocess.check_output(["lean", "--run", DERIVE, *args], text=True)


def check(root, name, source):
    path = root / (name + ".lean")
    path.write_text(source)
    obj = path.with_suffix(".olean")
    command = ["lean", "-EhasSorry", "-j1", "-Dprofiler=true", "-Dprofiler.threshold=0",
               "-R", root, "-o", obj, path]
    env = dict(os.environ, LEAN_PATH=str(root) + os.pathsep + os.environ["LEAN_PATH"])
    result = run_attempt(list(map(str, command)), cwd=Path.cwd(), prefix=root / name,
                         limits=Limits(wall=90, cpu=(45, 46), output_bytes=32 * 1024**2), env=env)
    if not result["success"]:
        raise RuntimeError((name, result["status"], (result.get("stderr") or "")[-1000:],
                            (result.get("stdout") or "")[-1000:]))
    wall = result["wall_seconds"]
    text = result["stdout"] + "\n" + result["stderr"]
    times = CHECK.findall(text)
    if not times:
        raise RuntimeError("missing type checking profile")
    kernel = sum(float(n) * (1000 if unit == "s" else 1) for n, unit in times)
    print(name, f"{kernel:.1f}", f"{wall:.2f}", result["max_rss_kib"] // 1024,
          path.stat().st_size, obj.stat().st_size, flush=True)


def run(root):
    print("module checking_ms elapsed_s peak_MiB source_bytes olean_bytes")
    theory = THEORIES / "rows.theory"
    (root / theory.name).write_bytes(theory.read_bytes())
    evidence = emit("prepare", "theory", theory)
    # Same literal rows, with the earlier whole-file check in place of the line witness.
    header, sep, _ = evidence.partition("theorem read :")
    if not sep:
        raise RuntimeError("unexpected prepared module")
    check(root, "Whole", header + "theorem read : rows input = data := by decide +kernel\n"
          "end PreparedTheory\n")
    check(root, "PreparedTheory", evidence)
    check(root, "Prepared", (THEORIES / "Prepared.lean").read_text())

    maps = SOURCES / "spin.maps"
    script = SOURCES / "spin.proofs"
    check(root, "PreparedMaps", emit("prepare", "maps", maps))
    check(root, "PreparedProofs", emit("prepare", "proofs", script))
    for name, label, model in [("Goal", "goal", "test"), ("Other", "exchanged", "simple")]:
        check(root, "Direct" + name, emit(maps, script, "emit", label, model))
        check(root, name, emit(maps, script, "reuse", label, model))

    changed = root / "changed"
    changed.mkdir()
    shutil.copy(root / "PreparedMaps.olean", changed)
    revised = changed / "edited.proofs"
    revised.write_text(script.read_text().replace("send spinBack flipped", "send spinBack alternate"))
    check(changed, "PreparedProofs", emit("prepare", "proofs", revised))
    check(changed, "Edited", emit(maps, revised, "reuse", "goal", "test"))


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        run(Path(directory))
