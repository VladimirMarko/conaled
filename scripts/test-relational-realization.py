#!/usr/bin/env python3
"""Execute the public relational clients and inspect their compiled artifacts."""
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
IMPORT = "import Examples.RelationalRealization\n"
OPEN = "open IntervalAnalysis IntervalAnalysis.RealizationExamples\n"
MAIN = IMPORT + OPEN + '''
def showBox (I : Interval) : String := s!"{I.lo},{I.hi}"
def main (args : List String) : IO Unit := do
  let n : ℚ := (args.headD "1").toNat!
  let c : Interval := ⟨n, n + 1⟩
  let i : Interval := ⟨-1, 2⟩
  IO.println s!"selected={showBox (runSelected c i)}"
  IO.println s!"indexed={showBox (runIndexed c i)}"
  IO.println s!"direct={showBox (runDirect c i)}"
  IO.println s!"pasted={showBox (runPasted i)}"
  IO.println s!"indexed-pasted={showBox (runIndexedPasted i)}"
  IO.println s!"witness-observation={showBox runWitnessObservation}"
  IO.println s!"full-witness={((fullWitnessNeg zeroWitness).val.2)},{((fullWitnessNeg oneWitness).val.2)}"
'''
EXPECTED = {
    "1": "selected=-5,38\nindexed=-5,38\ndirect=-5,38\n",
    "0": "selected=-10,26\nindexed=-10,26\ndirect=-10,26\n",
}
SUFFIX = ("pasted=0,3\nindexed-pasted=0,3\n"
          "witness-observation=1,3\nfull-witness=0,-1\n")
NEGATIVES = {
    "semantic": ('''
def demandedSemantic (x : ℚ) : ℚ := increment.recover.spec x
''', "recover"),
    "witness": ('''
def demandedWitness (w : (Relational.witness representation).R) :=
  (Relational.witnessSquare increment.recover).impl w
''', "recover"),
    "unErased": ('''
def unErased : Relational.RelSquare representation representation where
  impl := HigherOrder.increment
  spec x := chosen (x + 1)
  preserves := by intro I x h; simpa using HigherOrder.increment_represents h
''', "chosen"),
}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    if len(sys.argv) > 2:
        raise SystemExit("usage: test-relational-realization.py [new-artifact-directory]")
    if len(sys.argv) == 2:
        art = Path(sys.argv[1]).resolve()
        art.mkdir()
    else:
        art = Path(tempfile.mkdtemp(prefix="relational-realization-", dir="/tmp/opencode"))
    print(f"Artifacts: {art}", flush=True)
    timings = {}
    commands = {}

    def run(name, command, expected=0):
        start = time.monotonic()
        p = subprocess.run(command, cwd=ROOT, capture_output=True, text=True)
        timings[name] = time.monotonic() - start
        commands[name] = {"command": command, "exit": p.returncode}
        (art / f"{name}.txt").write_text(p.stdout + p.stderr)
        if p.returncode != expected:
            raise RuntimeError(f"{name}: exit {p.returncode}\n{p.stdout}{p.stderr}")
        return p.stdout + p.stderr

    run("build", ["lake", "build", "Examples.RelationalRealization"])
    (art / "Main.lean").write_text(MAIN)
    for arg, prefix in EXPECTED.items():
        result = run(f"interpreter-{arg}",
                     ["lake", "env", "lean", "-EhasSorry", "--run", str(art / "Main.lean"), arg])
        assert result == prefix + SUFFIX, result

    for name, (source, dependency) in NEGATIVES.items():
        path = art / f"Negative-{name}.lean"
        path.write_text(IMPORT + OPEN + source)
        result = run(f"negative-{name}", ["lake", "env", "lean", "-EhasSorry", str(path)], 1)
        assert "failed to compile definition" in result and "noncomputable" in result, result
        assert dependency in result, result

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
    inputs = {}
    sources = []
    for mod in modules.splitlines():
        if mod.split(".")[0] in ("Init", "Lean", "Std", "Lake"):
            continue
        rel = Path(*mod.split(".")).with_suffix(".c")
        found = [root / rel for root in roots if (root / rel).is_file()]
        if len(found) != 1:
            raise RuntimeError(f"Expected one generated C source for {mod}: {found}")
        src = found[0]
        inputs[str(src)] = digest(src)
        dst = cdir / f"{mod}.c"
        shutil.copyfile(src, dst)
        sources.append(dst)
    sources.append(art / "Main.c")

    client = (cdir / "Examples.RelationalRealization.c").read_text()
    adapter = (cdir / "SquareKit.RelationalRealization.c").read_text()
    for forbidden in ("Erased_out", "Classical_choose", "RealizationExamples_chosen",
                      "RealizationExamples_lower"):
        assert forbidden not in client + adapter, forbidden
    for exported in ("_runSelected(", "_runIndexed(", "_runDirect(", "_runPasted(",
                     "_runIndexedPasted(", "_fullWitnessNeg("):
        assert exported in client, exported
    assert "HigherOrder_compile" in client
    (art / "inspection.txt").write_text(
        "Client and adapter contain no Erased.out, Classical.choose, chosen or lower reference.\n"
        "Runner exports and the existing HigherOrder.compile call are present.\n"
        "The copied C files retain complete bodies for inspection.\n")

    def compile_one(pair):
        i, src = pair
        obj = art / f"{i}.o"
        run(f"cc-{i}", ["leanc", "-O2", "-c", str(src), "-o", str(obj)])
        return obj

    with ThreadPoolExecutor(max_workers=4) as pool:
        objects = list(pool.map(compile_one, enumerate(sources)))
    run("link", ["leanc", "-O2", "-o", str(art / "run"), *map(str, objects)])
    for arg, prefix in EXPECTED.items():
        result = run(f"native-{arg}", [str(art / "run"), arg])
        assert result == prefix + SUFFIX, result
    for src, sha in inputs.items():
        assert digest(Path(src)) == sha, src

    run("revision", ["git", "rev-parse", "HEAD"])
    run("toolchain", ["lean", "--version"])
    tracked = subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT).decode().split("\0")
    relevant = [p for p in tracked if p.endswith(".lean") or p in
                ("lean-toolchain", "lakefile.toml", "lake-manifest.json", "flake.lock")]
    relevant += ["SquareKit/RelationalRealization.lean", "Examples/RelationalRealization.lean",
                 "scripts/test-relational-realization.py"]
    (art / "source-inputs.json").write_text(json.dumps(
        {p: digest(ROOT / p) for p in sorted(set(relevant))}, indent=2) + "\n")
    (art / "c-inputs.json").write_text(json.dumps(inputs, indent=2) + "\n")
    (art / "timings.json").write_text(json.dumps(timings, indent=2) + "\n")
    (art / "commands.json").write_text(json.dumps(commands, indent=2) + "\n")
    (art / "outputs.json").write_text(json.dumps(
        {str(p.relative_to(art)): digest(p) for p in [*sources, art / "run"]}, indent=2) + "\n")
    print(f"PASS: three matched callers and witness/pasting clients; two inputs; "
          f"interpreter/native agreement; three compiler rejections; {len(sources)} C sources linked")


if __name__ == "__main__":
    main()
