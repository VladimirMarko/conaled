#!/usr/bin/env python3
"""Check composed and direct head selection in the interpreter and native code."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
IMPORT = "import Examples.SortingHead\n"
EXPECTED = {
    "5": "empty:sort=none;direct=none\nsingleton:sort=5:only;direct=5:only\n"
         "duplicates:sort=5:first;direct=5:first\nequal-keys:sort=5:first;direct=5:first\n",
    "-2": "empty:sort=none;direct=none\nsingleton:sort=-2:only;direct=-2:only\n"
          "duplicates:sort=-2:first;direct=-2:first\nequal-keys:sort=-2:first;direct=-2:first\n",
    "-8": "empty:sort=none;direct=none\nsingleton:sort=-8:only;direct=-8:only\n"
          "duplicates:sort=-3:low;direct=-3:low\nequal-keys:sort=-8:first;direct=-8:first\n",
}
COMMON = ("represented:sort=5:first;tag=17;direct=5:first;tag=17\n"
          "adversarial:sort=256:first;direct=256:first\n"
          "work:measured=256:first;comparisons=257;visits=258;sorting-comparisons=33153\n")
EXPECTED = {arg: output + COMMON for arg, output in EXPECTED.items()}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    if len(sys.argv) > 2:
        raise SystemExit("usage: test-sorting-head.py [new-artifact-directory]")
    if len(sys.argv) == 2:
        art = Path(sys.argv[1]).resolve()
        art.mkdir()
    else:
        art = Path(tempfile.mkdtemp(prefix="sorting-head-", dir="/tmp/opencode"))
    print(f"Artifacts: {art}", flush=True)
    timings = {}

    def run(name, command, expected=0):
        start = time.monotonic()
        p = subprocess.run(command, cwd=ROOT, capture_output=True, text=True)
        timings[name] = time.monotonic() - start
        (art / f"{name}.txt").write_text(p.stdout + p.stderr)
        if p.returncode != expected:
            raise RuntimeError(f"{name}: exit {p.returncode}\n{p.stdout}{p.stderr}")
        return p.stdout + p.stderr

    paths = subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT).decode().split("\0")
    paths = [p for p in paths if p.endswith(".lean") or p in
             ("lean-toolchain", "lakefile.toml", "lake-manifest.json", "flake.lock")]
    paths += ["Applications/Sorting/Head.lean", "Applications/Resources/SortingHead.lean",
              "Examples/SortingHead.lean",
              "scripts/run-sorting-head.lean", "scripts/test-sorting-head.py"]
    inputs = {p: digest(ROOT / p) for p in sorted(set(paths))}
    (art / "source-inputs.json").write_text(json.dumps(inputs, indent=2) + "\n")
    run("revision", ["git", "rev-parse", "HEAD"])
    run("toolchain", ["lean", "--version"])
    run("build", ["lake", "build", "Examples.SortingHead"])
    shutil.copyfile(ROOT / "scripts/run-sorting-head.lean", art / "Main.lean")
    for arg, expected in EXPECTED.items():
        result = run(f"interpreted-{arg}", ["lake", "env", "lean", "-EhasSorry",
                     "--run", str(art / "Main.lean"), arg])
        assert result == expected, result

    # Demanding the mathematical choice at runtime is still rejected.
    (art / "Negative.lean").write_text(IMPORT + '''
def demanded (xs : List Int) :=
  Applications.Sorting.Head.mathematicalSort id xs
''')
    rejected = run("negative", ["lake", "env", "lean", "-EhasSorry",
                   str(art / "Negative.lean")], expected=1)
    assert "failed to compile definition" in rejected and "mathematicalSort" in rejected
    assert "noncomputable" in rejected

    run("emit", ["lake", "env", "lean", "-EhasSorry", f"--root={art}",
                 "-c", str(art / "Main.c"), str(art / "Main.lean")])
    (art / "Modules.lean").write_text(IMPORT + '''import Lean
run_cmd do
  let e ← Lean.getEnv
  for m in e.header.moduleNames do
    Lean.logInfo m.toString
''')
    modules = run("modules", ["lake", "env", "lean", str(art / "Modules.lean")])
    roots = [ROOT / ".lake/build/ir"] + list((ROOT / ".lake/packages").glob("*/.lake/build/ir"))
    cdir = art / "c"
    cdir.mkdir()
    cinputs = {}
    sources = []
    for mod in modules.splitlines():
        if mod.split(".")[0] in ("Init", "Lean", "Std", "Lake"):
            continue
        rel = Path(*mod.split(".")).with_suffix(".c")
        found = [p / rel for p in roots if (p / rel).is_file()]
        if len(found) != 1:
            raise RuntimeError(f"Expected one generated C source for {mod}: {found}")
        src = found[0]
        cinputs[str(src)] = digest(src)
        dst = cdir / f"{mod}.c"
        shutil.copyfile(src, dst)
        sources.append(dst)
    sources.append(art / "Main.c")

    inspected = ["Applications.Sorting.Head", "Applications.Resources.SortingHead", "Examples.SortingHead",
                 "SquareKit.ExecutableRealization"]
    with (art / "inspection.txt").open("w") as out:
        for mod in inspected:
            text = (cdir / f"{mod}.c").read_text()
            for forbidden in ("Erased_out", "Classical_choose", "mathematicalSort", "sortingModel"):
                assert forbidden not in text, (mod, forbidden)
            out.write(f"MODULE {mod}: no erased recovery, choice or mathematical sort/model.\n")
            out.write(text + "\n")
    selected = (cdir / "Applications.Sorting.Head.c").read_text()
    for symbol in ("_Head_insertion", "_Head_pipeline", "_Head_run", "_Head_select",
                   "Optimization_Thinning_argmin", "ExecutableRealization_horizontal", "List_head_x3f"):
        assert symbol in selected, symbol

    # Inspect direct selection's exported body and specialized recursive worker.
    # These checks are pinned-compiler artifact evidence, not semantic proofs.
    bodies = []
    for pattern in (r"_Head_select___redArg", r"_argmin___at___\w*Head_select_spec__0___redArg"):
        match = re.search(r"LEAN_EXPORT lean_object\* \w*" + pattern + r"\([^;\n]*\)\{", selected)
        assert match, pattern
        start = match.start()
        depth = 1
        end = match.end()
        while depth:
            depth += (selected[end] == "{") - (selected[end] == "}")
            end += 1
        body = selected[start:end]
        for forbidden in ("_Head_insertion", "_Head_pipeline", "DecodedInsertion_sort", "insertionSort"):
            assert forbidden not in body, forbidden
        bodies.append(body)
    (art / "direct-inspection.txt").write_text("\n\n".join(bodies) + "\n")

    # Compile copies, never write into shared dependency caches.
    def compile_one(pair):
        i, src = pair
        obj = art / f"{i}.o"
        run(f"cc-{i}", ["leanc", "-O2", "-c", str(src), "-o", str(obj)])
        return obj

    with ThreadPoolExecutor(max_workers=4) as pool:
        objects = list(pool.map(compile_one, enumerate(sources)))
    run("link", ["leanc", "-O2", "-o", str(art / "run"), *map(str, objects)])
    for arg, expected in EXPECTED.items():
        result = run(f"native-{arg}", [str(art / "run"), arg])
        assert result == expected, result
    for src, sha in cinputs.items():
        assert digest(Path(src)) == sha, src
    for src, sha in inputs.items():
        assert digest(ROOT / src) == sha, src
    (art / "c-inputs.json").write_text(json.dumps(cinputs, indent=2) + "\n")
    (art / "timings.json").write_text(json.dumps(timings, indent=2) + "\n")
    (art / "outputs.json").write_text(json.dumps(
        {str(p.relative_to(art)): digest(p) for p in [*sources, art / "run"]},
        indent=2) + "\n")
    print(f"PASS: both routes on six cases for three runtime inputs; exact measured work; "
          f"interpreter/native agreement; demanded-choice rejection; direct worker and C inspected; "
          f"{len(sources)} C sources linked")


if __name__ == "__main__":
    main()
