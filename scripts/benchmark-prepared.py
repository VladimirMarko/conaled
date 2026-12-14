"""Linux. Run from the project root via lake env python3 after building the imports."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from time import perf_counter

from measurement import Limits, run_attempt

DERIVE = Path("scripts/Derive.lean")
SOURCES = Path("experiments/interpretations")
THEORIES = Path("experiments/theory-files")
CHECK = re.compile(r"^type checking took ([\d.]+)(ms|s)$", re.MULTILINE)


def emit(*args):
    return subprocess.check_output(["lean", "--run", DERIVE, *args], text=True)


def environment(root):
    return dict(os.environ, LEAN_PATH=str(root) + os.pathsep + os.environ["LEAN_PATH"])


def check(root, name, source, *, details=False):
    path = root / (name + ".lean")
    path.write_text(source)
    obj = path.with_suffix(".olean")
    command = ["lean", "-EhasSorry", "-j1", "-Dprofiler=true", "-Dprofiler.threshold=0",
               "-R", root, "-o", obj, path]
    env = environment(root)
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
    extra = []
    if details:
        value, unit = re.findall(r"^import took ([\d.]+)(ms|s)$", text, re.MULTILINE)[0]
        extra.append(f"{float(value) * (1000 if unit == 's' else 1):.1f}")
    print(name, f"{kernel:.1f}", f"{wall:.2f}", result["max_rss_kib"] // 1024,
          path.stat().st_size, obj.stat().st_size, *extra, flush=True)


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


PROOFS = """import Lean
import PreparedProofs
open Lean
run_cmd do
  let h := (← getEnv).header
  let some i := h.moduleNames.idxOf? `PreparedProofs | throwError "missing prepared input"
  let mut count : Nat := 0
  let mut size : Nat := 0
  for ci in h.moduleData[i]!.constants do
    if let .thmInfo info := ci then
      count := count + 1
      size := size + info.value.sizeWithoutSharing
  logInfo m!"proofs {count} nodes {size}"
"""


def sample(role, large):
    if role == "theory":
        # The first binding is hidden by the next one. Vary its right side.
        prior = (THEORIES / "rows.theory").read_text()
        first = "let z get:x:v\n"
        text = prior.replace("program prior\n", "program prior\n" + first * (20 if large else 1))
        return text, text.replace(first, "let z get:v:v\n", 1)
    text = (SOURCES / "spin.proofs").read_text()
    if not large:
        for start, end in [("instantiate exchanged", "instantiate twice"),
                           ("law twiceBack", "law resting"), ("law fixedBack", "law stopped"),
                           ("send twiceBack", "send resting")]:
            text = text[:text.index(start)] + text[text.index(end):]
    return text, text.replace("spinBack flipped", "spinBack alternate")


def edits(root):
    print("module checking_ms elapsed_s peak_MiB source_bytes olean_bytes import_ms")
    maps = SOURCES / "spin.maps"
    check(root, "PreparedMaps", emit("prepare", "maps", maps), details=True)
    for role in ("theory", "proofs"):
        module = "Prepared" + role.title()
        for large in (False, True):
            for mode in ("prepare", "prepare-characters"):
                for index, text in enumerate(sample(role, large)):
                    work = root / f"{role}-{int(large)}-{mode}-{index}"
                    work.mkdir()
                    file = work / ("rows.theory" if role == "theory" else "spin.proofs")
                    file.write_text(text)
                    print(work.name, file.stat().st_size, flush=True)
                    started = perf_counter()
                    source = emit(mode, role, file)
                    print(f"emit_ms {(perf_counter() - started) * 1000:.1f}")
                    check(work, module, source, details=True)
                    check(work, "Current", current(module, file.name), details=True)
                    if role == "theory":
                        request = (THEORIES / "Prepared.lean").read_text()
                    else:
                        shutil.copy(root / "PreparedMaps.olean", work)
                        request = emit(maps, file, "reuse", "goal", "test")
                    check(work, "Request", request, details=True)
                    if index:
                        check(work, "Repeated", request, details=True)
                    count = PROOFS.replace("PreparedProofs", module)
                    result = subprocess.run(["lean", "-j1", "-EhasSorry", "--stdin"],
                                            env=environment(work), text=True, input=count,
                                            stdout=subprocess.PIPE, check=True)
                    print(result.stdout.strip(), flush=True)
    combined(root)


def combined(root):
    """Reconstruct the earlier single-file input and retain both generated claims."""
    folder = SOURCES / "sharing"
    parts = {}
    for name in ("source", "routes", "target", "models"):
        for block in (folder / (name + ".paths")).read_text().strip().split("\n\n"):
            key = block.split()[1]
            if key in parts:
                raise ValueError(f"duplicate section {key}")
            parts[key] = block
    order = ("S", "M", "T", "F", "B", "G", "forward", "reverse", "test", "simple")
    work = root / "combined"
    work.mkdir()
    file = work / "Combined.paths"
    file.write_text("\n\n".join(parts.pop(k) for k in order) + "\n")
    if parts:
        raise ValueError("unexpected sections")
    print("combined", file.stat().st_size, flush=True)
    check(work, "PreparedTheory", emit("prepare-characters", "theory", file), details=True)
    original = subprocess.check_output([
        "lean", "--run", "scripts/Shared.lean", file, "--", "emit",
        "forward", "move", "goal", "test", "flipBack:stopped", "0:0:0:2:2:2:1:1:1",
        "reverse", "move", "goal", "test", "fixedBack:stopped", "0:0:0:1:1:1:2:2:2",
    ], text=True)
    _, separator, claims = original.partition("namespace Case0")
    if not separator or claims.count("theorem replay : Evidence") != 2:
        raise ValueError("unexpected shared requests")
    header = """import PreparedTheory
import Examples.SharedReplay
open SquareKit.FiniteTheory SquareKit.FiniteTheory.Shared
def input := include_str "Combined.paths"
def inputs := [input]
def tokens := PreparedTheory.data
theorem readInputs : inputs.flatMap rows = tokens := by
  simp only [inputs,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  exact PreparedTheory.current input rfl
"""
    check(work, "Combined", header + separator + claims, details=True)


def current(module, filename):
    return f"""import {module}
open SquareKit.FiniteTheory
def text := include_str "{filename}"
theorem fresh : rows text = {module}.data := {module}.current text rfl
"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--edits", action="store_true")
    with tempfile.TemporaryDirectory() as directory:
        (edits if parser.parse_args().edits else run)(Path(directory))
