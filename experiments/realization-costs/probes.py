#!/usr/bin/env python3
"""Generate matched compile fixtures. No timing data are collected here."""
import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path.cwd() / "experiments/realization-costs"))
import run as common

HEADER = """import Trial
open RealizationCosts
open SquareKit.RelationalRealization
open IntervalAnalysis.RealizationExamples
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
"""
BOX_MAIN = """
def main (args : List String) : IO Unit := do
  let x := (args[0]?.getD "2").toNat!
  let I : IntervalAnalysis.Interval := ⟨-1, x⟩
  let out := observe I
  IO.println (Lean.toJson [toString out.lo, toString out.hi]).compress
"""


def fixtures():
    for n in (8, 128):
        for arm in ("direct", "erased", "indexed", "original"):
            recipes = {
                "direct": f"StackMachine.compileCode (Stack.source {n})",
                "erased": f"(StackMachine.compileRealization StackMachine.RealizationExamples.mathematical (Stack.source {n})).value",
                "indexed": f"(StackMachine.IndexedCode.ofTerm StackMachine.RealizationExamples.mathematical (Stack.source {n})).value",
                "original": f"(FirstOrderCompiler.compile (StackMachine.target StackMachine.RealizationExamples.Prim StackMachine.RealizationExamples.execute) (Stack.source {n})).code",
            }
            proof = "rfl" if arm == "direct" else f"Stack.{arm}_eq_direct (Stack.source {n})"
            body = f"""
def artifact := {recipes[arm]}
theorem matched : artifact = Stack.direct (Stack.source {n}) := {proof}
def main (args : List String) : IO Unit := do
  let x := (args[0]?.getD "7").toNat!
  let out := StackMachine.run StackMachine.RealizationExamples.execute
    (artifact [.base]) (((),x),(99,()))
  IO.println (Lean.toJson [out.1,out.2.1]).compress
"""
            yield f"stack-{n}", arm, HEADER + body, [n+7, 99], ["7"]
    for arm in ("direct", "erased", "indexed"):
        t = "IntervalAnalysis.HigherOrder.capturedLambda"
        expr = {"direct": f"(IntervalAnalysis.HigherOrder.compile {t}).impl",
                "erased": f"(selected {t}).value",
                "indexed": f"(show Indexed (model {t}) from ⟨(IntervalAnalysis.HigherOrder.compile {t}).impl, rfl⟩).value"}[arm]
        body = f"""
def artifact := {expr}
theorem matched : artifact = Interval.direct {t} := rfl
def observe (I : IntervalAnalysis.Interval) :=
  ((IntervalAnalysis.HigherOrder.compile IntervalAnalysis.HigherOrder.iterateTwice).impl ())
    (artifact ((),⟨1,2⟩)) I
"""
        yield "capture", arm, HEADER + body + BOX_MAIN, ["-5", "38"], ["2"]
    for arm in ("direct", "erased", "indexed"):
        expr = {
            "direct": "((Applications.Sorting.Head.sorting k d).value xs).head?",
            "erased": "Applications.Sorting.Head.run k d xs",
            "indexed": """Id.run do
  let s : SquareKit.ExecutableRealization.Indexed (Applications.Sorting.Head.sortingModel k d) :=
    ⟨(Applications.Sorting.Head.sorting k d).value, rfl⟩
  let h : SquareKit.ExecutableRealization.Indexed (Applications.Sorting.Head.headModel d) :=
    ⟨List.head?, rfl⟩
  return (SquareKit.ExecutableRealization.Indexed.stagedHorizontal h s).value xs""",
        }[arm]
        body = f"""
def artifact (k : Int → Int) (d : Selection.Record → Int) (xs : List Selection.Record) :=
  {expr}
theorem matched (k : Int → Int) (d : Selection.Record → Int) (xs : List Selection.Record) :
    artifact k d xs = Selection.genericSort k d xs := rfl
def main (args : List String) : IO Unit := do
  let offset := (args[0]?.getD "10").toNat!
  let out := artifact (Selection.key false true) (fun r => r.1 - Int.ofNat offset)
    (Selection.input 16 3)
  IO.println (Lean.toJson (out.map (fun r => [toString r.1,toString r.2]))).compress
"""
        xs = common.rows(16, 3)
        winner = max(xs, key=lambda r: common.key(r[0]-10, False, True))
        yield "selection", arm, HEADER + body, list(map(str, winner)), ["10"]
    for n in (0, 8, 32, 128):
        for arm in ("direct", "erased", "indexed"):
            if arm == "direct":
                declarations = ["def node0 : IntervalAnalysis.Interval → IntervalAnalysis.Interval := id"]
            elif arm == "erased":
                declarations = ["def node0 := identity IntervalAnalysis.representation"]
            else:
                declarations = ["def node0 : Indexed (Interval.chainModel 0) := ⟨id,rfl⟩"]
            project = "" if arm == "direct" else ".value"
            declarations.append(f"theorem node0_eq : node0{project} = Interval.directChain 0 := rfl")
            for i in range(1, n+1):
                expr = {"direct": f"fun x => IntervalAnalysis.HigherOrder.increment (node{i-1} x)",
                        "erased": f"horizontal increment node{i-1}",
                        "indexed": f"Indexed.horizontal indexedIncrement node{i-1}"}[arm]
                declarations.append(f"def node{i} := {expr}")
                declarations.append(f"""theorem node{i}_eq :
    node{i}{project} = Interval.directChain {i} := by
  change (fun x => IntervalAnalysis.HigherOrder.increment (node{i-1}{project} x)) =
    (fun x => IntervalAnalysis.HigherOrder.increment (Interval.directChain {i-1} x))
  rw [node{i-1}_eq]""")
            selected = f"node{n}" + project
            body = "\n".join(declarations) + f"""
def artifact := {selected}
theorem matched : artifact = Interval.directChain {n} := node{n}_eq
def observe := artifact
"""
            yield f"unrolled-{n}", arm, HEADER + body + BOX_MAIN, [str(n-1), str(n+2)], ["2"]
    for arm in ("old", "new"):
        body = f"""
def artifact (n : Nat) :=
  Bridge.{arm}Twice (Bridge.{arm}Capture n false)
def main (args : List String) : IO Unit := do
  let n := (args[0]?.getD "7").toNat!
  let out := Bridge.{arm}Apply (artifact n) (5,true)
  IO.println (Lean.toJson [toString out.1,toString out.2]).compress
theorem matched (n x : Nat) :
    Bridge.{arm}Apply (artifact n) (x,true) = (n+(n+x),true) := rfl
"""
        yield "carriers", arm, HEADER + body, ["19", "true"], ["7"]


def generate(output):
    output.mkdir()
    manifest = []
    for group, arm, source, expected, args in fixtures():
        target = output / f"{group}-{arm}"
        target.mkdir()
        path = target / "Probe.lean"
        path.write_text(source)
        manifest.append({"group": group, "arm": arm, "source": str(path),
                         "sha256": common.sha(path), "expected": expected, "args": args})
    common.save(output / "fixtures.json", manifest)
    print(f"Generated {len(manifest)} fixtures; no timing")


def check(output, artifacts):
    env = common.lean_env(artifacts)
    results = []
    for row in json.loads((output / "fixtures.json").read_text()):
        source = Path(row["source"])
        assert common.sha(source) == row["sha256"]
        print(source.parent.name, flush=True)
        try:
            common.run(source.parent, "emit", ["lean", "-EhasSorry", f"--root={source.parent}",
                "-o", str(source.with_suffix(".olean")), "-c", str(source.with_suffix(".c")),
                str(source)], env=env, timeout=120)
            text = common.run(source.parent, "interpreted", ["lean", "-EhasSorry",
                f"--root={source.parent}", "--run", str(source), *row["args"]], env=env, timeout=120)
            assert json.loads(text) == row["expected"], row
            results.append(dict(fixture=source.parent.name, status="ok"))
        except Exception as error:
            results.append(dict(fixture=source.parent.name, status="failed", error=str(error)))
        common.save(output / "checks.json", results)
    if any(r["status"] != "ok" for r in results):
        raise RuntimeError("some fixture checks failed; retained all attempts in checks.json")
    print("PASS fixture proofs and interpreted expected outputs; no timing")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("action", choices=("generate", "check"))
    p.add_argument("output", type=Path)
    p.add_argument("--artifacts", type=Path)
    args = p.parse_args()
    if args.action == "generate":
        generate(args.output.resolve())
    else:
        check(args.output.resolve(), args.artifacts.resolve())
