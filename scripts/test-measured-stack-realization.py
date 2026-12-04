#!/usr/bin/env python3
"""Run in the pinned dev shell; retain compiler, native and negative evidence."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
IMPORT = "import Examples.MeasuredStackRealization\n"
OPEN = "open StackMachine StackMachine.MeasuredRealizationExamples\n"
MAIN = IMPORT + OPEN + '''
def main (args : List String) : IO Unit := do
  let n := (args.headD "6").toNat!
  let e := empty n
  let t := nested n
  let a := adapted n
  let c := composedNested n
  let p := padded n
  IO.println s!"empty={e.1.1.1},{e.1.1.2};cost={e.2}"
  IO.println s!"nested={t.1.1.1},{t.1.1.2};tail={t.1.2.1.1},{t.1.2.1.2},{t.1.2.2.1};cost={t.2}"
  IO.println s!"adapter={a.1.1.1},{a.1.1.2};tail={a.1.2.1.1},{a.1.2.1.2},{a.1.2.2.1};cost={a.2}"
  IO.println s!"composed={c.1.1};tail={c.1.2.1.1},{c.1.2.1.2},{c.1.2.2.1};cost={c.2}"
  IO.println s!"padded={p.1.1.1},{p.1.1.2};cost={p.2}"
'''
EXPECTED = {
    "6": "empty=30,6;cost=29\nnested=30,6;tail=17,23,91;cost=29\n"
         "adapter=30,6;tail=17,23,91;cost=29\ncomposed=34;tail=17,23,91;cost=31\n"
         "padded=30,6;cost=33\n",
    "0": "empty=12,0;cost=29\nnested=12,0;tail=17,23,91;cost=29\n"
         "adapter=12,0;tail=17,23,91;cost=29\ncomposed=16;tail=17,23,91;cost=31\n"
         "padded=12,0;cost=33\n",
}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    if len(sys.argv) > 2:
        raise SystemExit("usage: test-measured-stack-realization.py [new-artifact-directory]")
    if len(sys.argv) == 2:
        art = Path(sys.argv[1]).resolve()
        art.mkdir()
    else:
        art = Path(tempfile.mkdtemp(prefix="conaled-measured-stack-"))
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

    run("build", ["lake", "build", "Examples.MeasuredStackRealization"])
    (art / "Main.lean").write_text(MAIN)
    for arg, expected in EXPECTED.items():
        result = run(f"interpreted-{arg}", ["lake", "env", "lean", "-EhasSorry",
                     "--run", str(art / "Main.lean"), arg])
        assert result == expected, result

    # The same code with a demanded noncomputable interpreter must be rejected.
    (art / "Negative.lean").write_text(IMPORT + OPEN + '''
def demanded (n : Nat) :=
  runMeasured HeldOut.meaning (code []) (((), n), ())
''')
    rejected = run("negative", ["lake", "env", "lean", "-EhasSorry",
                   str(art / "Negative.lean")], expected=1)
    assert "failed to compile definition" in rejected and "HeldOut.meaning" in rejected
    assert "noncomputable" in rejected

    run("emit", ["lake", "env", "lean", "-EhasSorry", f"--root={art}", "-c", str(art / "Main.c"),
                 str(art / "Main.lean")])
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
    inputs = {}
    sources = []
    for mod in modules.splitlines():
        if mod.split(".")[0] in ("Init", "Lean", "Std", "Lake"):
            continue
        rel = Path(*mod.split(".")).with_suffix(".c")
        found = [p / rel for p in roots if (p / rel).is_file()]
        if len(found) != 1:
            raise RuntimeError(f"Expected one generated C source for {mod}: {found}")
        src = found[0]
        inputs[str(src)] = digest(src)
        dst = cdir / f"{mod}.c"
        shutil.copyfile(src, dst)
        sources.append(dst)
    sources.append(art / "Main.c")

    selected = (cdir / "Examples.MeasuredStackRealization.c").read_text()
    for forbidden in ("Erased_out", "Classical_choose", "HeldOut_meaning"):
        assert forbidden not in selected, forbidden
    for exported in ("_empty(", "_nested(", "_adapted(", "_composedNested(", "_padded("):
        assert exported in selected, exported
    assert "runMeasured" in selected
    (art / "inspection.txt").write_text(
        "Selected client C contains measured execution and all five runner exports; "
        "no Erased.out, Classical.choose or HeldOut.meaning reference.\n" + selected)

    def compile_one(pair):
        i, src = pair
        obj = art / f"{i}.o"
        run(f"cc-{i}", ["leanc", "-O2", "-c", str(src), "-o", str(obj)])
        return obj

    with ThreadPoolExecutor(max_workers=8) as pool:
        objects = list(pool.map(compile_one, enumerate(sources)))
    run("link", ["leanc", "-O2", "-o", str(art / "run"), *map(str, objects)])
    for arg, expected in EXPECTED.items():
        result = run(f"native-{arg}", [str(art / "run"), arg])
        assert result == expected, result
    for src, sha in inputs.items():
        assert digest(Path(src)) == sha, src
    (art / "c-inputs.json").write_text(json.dumps(inputs, indent=2) + "\n")
    (art / "timings.json").write_text(json.dumps(timings, indent=2) + "\n")
    run("revision", ["git", "rev-parse", "HEAD"])
    run("toolchain", ["lean", "--version"])
    tracked = subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT).decode().split("\0")
    relevant = [p for p in tracked if p.endswith(".lean") or p in
                ("lean-toolchain", "lakefile.toml", "lake-manifest.json", "flake.lock")]
    relevant += ["Applications/Stack/MeasuredRealization.lean", "Examples/MeasuredStackRealization.lean",
                 "scripts/test-measured-stack-realization.py"]
    (art / "source-inputs.json").write_text(json.dumps(
        {p: digest(ROOT / p) for p in sorted(set(relevant))}, indent=2) + "\n")
    (art / "outputs.json").write_text(json.dumps(
        {str(p.relative_to(art)): digest(p) for p in [*sources, art / "run"]}, indent=2) + "\n")
    print(f"PASS: five measured clients on two inputs, interpreter/native agreement, "
          f"demanded-interpreter rejection, client C inspected, {len(sources)} C sources linked")


if __name__ == "__main__":
    main()
