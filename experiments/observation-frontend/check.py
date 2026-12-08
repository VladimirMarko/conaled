#!/usr/bin/env python3
"""Check ordinary observations, exact diagnostics, interpreter/native execution."""
from concurrent.futures import ThreadPoolExecutor
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

ROOT = Path(__file__).resolve().parents[2]
OWNED = ["SquareKit.ObservationFrontend", "Examples.ObservationFrontend.Providers",
         "Examples.ObservationFrontend"]
EXPECTED = {
    "7": """direct=3 named=8 nested=8 let=12 composed=9
closure=13 dependent=0 sealed=8 primitive=9
horizontal=9 vertical=8 oracle-first=8 realized=9
recursive=12:true
selection=7:first empty=none singleton=7:only
sorted=[(7, "first"), (7, "second"), (0, "low")]
interval=-3:5
rich=0:1
fifo=[1, 2, 3]:some 3 stronger=left:right
""",
    "0": """direct=3 named=1 nested=1 let=5 composed=2
closure=6 dependent=0 sealed=1 primitive=2
horizontal=2 vertical=1 oracle-first=1 realized=2
recursive=5:true
selection=0:low empty=none singleton=0:only
sorted=[(0, "low"), (0, "first"), (0, "second")]
interval=-3:5
rich=0:1
fifo=[1, 2, 3]:some 3 stronger=left:right
""",
}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_opaque_boundaries(art, run):
    run("negative", ["lake", "env", "lean", "-EhasSorry",
                     "-R", "experiments/observation-frontend",
                     "-o", str(art / "Negative.olean"),
                     "experiments/observation-frontend/Negative.lean"])
    lean_path = run("opaque-lean-path", ["lake", "env", "printenv", "LEAN_PATH"]).strip()
    env = dict(os.environ, LEAN_PATH=str(art) + os.pathsep + lean_path)
    imported = art / "ImportedOpaque.lean"
    imported.write_text("""import Negative

/-- error: observation: unsupported partial definition spin; pure-total normalization does not preserve strict divergence -/
#guard_msgs in
observation importedDiscarded : Nat := (3, hiddenSpin 0).1

/-- error: observation: unsupported partial definition spin; pure-total normalization does not preserve strict divergence -/
#guard_msgs in
observation importedDemanded : Nat → Nat := hiddenSpinAgain

observation importedTotal : Nat → Nat := totalOpaque
example : importedTotal = importedTotal.source := importedTotal.correct
#guard importedTotal 2 == 3
""")
    run("opaque-imported", ["lean", "-EhasSorry", "-R", str(art), str(imported)], env=env)

    signature = art / "SignatureOnly.lean"
    signature.write_text("""module
public opaque signatureTotal (n : Nat) : Nat := n + 1
""")
    run("opaque-signature", ["lean", "-EhasSorry", "-R", str(art),
                            "-o", str(art / "SignatureOnly.olean"), str(signature)], env=env)
    metadata = art / "OpaqueMetadata.lean"
    # Invoke the actual elaborator against Lean's exported/import-all environments.
    # This probes missing dependency evidence, not support for importing legacy
    # frontend modules from new `module` files. Kernel checking is unchanged.
    metadata.write_text("""import SquareKit.ObservationFrontend

open Lean Elab Command in
/-- error: observation: unavailable dependency body for signatureTotal; expose dependency evidence before admitting this declaration to the pure-total setting -/
#guard_msgs in
run_cmd do
  enableInitializersExecution
  let env ← importModules #[{ module := `Lean }, { module := `SignatureOnly }] {}
    (loadExts := true) (level := .exported)
  withEnv env do
    elabCommand (← `(command| public section))
    SquareKit.ObservationFrontend.elabObservation
      (← `(command| observation signatureDemanded : Nat → Nat := $(mkIdent `signatureTotal):ident))

open Lean Elab Command in
/-- error: observation: unavailable dependency body for signatureTotal; expose dependency evidence before admitting this declaration to the pure-total setting -/
#guard_msgs in
run_cmd do
  enableInitializersExecution
  let env ← importModules #[{ module := `Lean }, { module := `SignatureOnly }] {}
    (loadExts := true) (level := .exported)
  withEnv env do
    elabCommand (← `(command| public section))
    SquareKit.ObservationFrontend.elabObservation
      (← `(command| observation signatureDiscarded : Nat :=
        (3, $(mkIdent `signatureTotal):ident 0).1))

open Lean Elab Command in
run_cmd do
  enableInitializersExecution
  let env ← importModules #[{ module := `Lean }, { module := `SignatureOnly, importAll := true }] {}
    (loadExts := true) (level := .exported)
  withEnv env do
    elabCommand (← `(command| public section))
    SquareKit.ObservationFrontend.elabObservation
      (← `(command| observation $(mkIdent `signatureAvailable):ident : Nat → Nat :=
        $(mkIdent `signatureTotal):ident))
    elabCommand (← `(command| #guard $(mkIdent `signatureAvailable):ident 2 == 3))
""")
    run("opaque-metadata", ["lean", "-EhasSorry", "-R", str(art), str(metadata)], env=env)
    (art / "opaque-boundary-inputs.json").write_text(json.dumps({
        p.name: digest(p) for p in (imported, signature, metadata)}, indent=2) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifacts", type=Path)
    parser.add_argument("--reuse-native", type=Path,
                        help="verify and reuse a completed run's unchanged C objects")
    args = parser.parse_args()
    art = args.artifacts.resolve()
    art.mkdir()
    records = []

    def run(label, command, env=None):
        start = time.monotonic()
        p = subprocess.run(command, cwd=ROOT, env=env, text=True, capture_output=True)
        (art / f"{label}.log").write_text(p.stdout + p.stderr)
        records.append(dict(label=label, command=list(map(str, command)),
                            exit=p.returncode, seconds=time.monotonic() - start,
                            lean_path=env.get("LEAN_PATH") if env else None))
        if p.returncode:
            raise RuntimeError(f"{label}: exit {p.returncode}; see {art}/{label}.log")
        return p.stdout

    paths = subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT).decode().split("\0")
    paths = [p for p in paths if p.endswith(".lean") or p in
             ("lean-toolchain", "lakefile.toml", "lake-manifest.json", "flake.lock")]
    paths += [m.replace(".", "/") + ".lean" for m in OWNED]
    paths += [str(p.relative_to(ROOT)) for p in Path(__file__).parent.glob("*")
              if p.suffix in (".py", ".lean", ".md")]
    sources = {p: digest(ROOT / p) for p in sorted(set(paths))}
    (art / "source-inputs.json").write_text(json.dumps(sources, indent=2) + "\n")
    try:
        run("head", ["git", "rev-parse", "HEAD"])
        toolchain = run("toolchain", ["lean", "--version"])
        run("native-compiler", ["leanc", "-v", "--version"])
        run("native-cflags", ["leanc", "--print-cflags"])
        run("native-ldflags", ["leanc", "--print-ldflags"])
        source_manifest = art / "source-policy-inputs.json"
        source_manifest.write_text(json.dumps(
            [m.replace(".", "/") + ".lean" for m in OWNED]) + "\n")
        run("source-policy", ["lean", "--run", "scripts/LeanSourceInfo.lean",
                              str(source_manifest)])
        run("build", ["lake", "build", "Examples.ObservationFrontend"])
        check_opaque_boundaries(art, run)
        run("realization-boundary", ["lake", "env", "lean", "-EhasSorry",
                                     "experiments/observation-frontend/RealizationBoundary.lean"])
        audit = art / "Audit.lean"
        audit.write_text("""import Examples.ObservationFrontend
import Lean.Util.CollectAxioms
import Lean.DeclarationRange
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let owned := #[`SquareKit.ObservationFrontend, `Examples.ObservationFrontend.Providers,
    `Examples.ObservationFrontend]
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    let some index := env.getModuleIdxFor? name | continue
    if !owned.contains env.header.moduleNames[index.toNat]! then continue
    if info.isUnsafe then
      if (declRangeExt.find? env name).isSome then
        throwError "User-written unsafe declaration: {name}"
      continue
    count := count + 1
    for ax in ← Lean.collectAxioms name do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Forbidden axiom {ax} in {name}"
  unless count > 0 do throwError "Empty audit"
  logInfo m!"Audited {count} safe declarations, including private/generated declarations"
""")
        run("focused-audit", ["lake", "env", "lean", "-EhasSorry", str(audit)])
        main_source = "experiments/observation-frontend/Main.lean"
        for arg, expected in EXPECTED.items():
            actual = run("interpreter-" + arg, ["lake", "env", "lean", "-EhasSorry",
                         "--run", main_source, arg])
            assert actual == expected, (arg, actual)
        run("emit", ["lake", "env", "lean", "-EhasSorry",
                     "-R", "experiments/observation-frontend", "-c", str(art / "Main.c"),
                     main_source])
        lean_path = run("lean-path", ["lake", "env", "printenv", "LEAN_PATH"]).strip()
        roots = [Path(p).parent.parent / "ir" for p in lean_path.split(os.pathsep)]
        copied = art / "c"
        copied.mkdir()
        native_inputs = {}
        ordered = []

        def visit(path):
            path = path.resolve()
            if str(path) in native_inputs:
                return
            native_inputs[str(path)] = digest(path)
            text = path.read_text()
            imports = next(line for line in text.splitlines() if line.startswith("// Imports:"))
            for module in re.findall(r"\bimport (?:all )?([A-Za-z0-9_.]+)", imports):
                if module.split(".")[0] in ("Init", "Lean", "Std", "Lake"):
                    continue
                rel = Path(module.replace(".", "/")).with_suffix(".c")
                choices = [p / rel for p in roots if (p / rel).is_file()]
                assert len(choices) == 1, (module, choices)
                visit(choices[0])
            dst = copied / f"{len(ordered)}.c"
            shutil.copyfile(path, dst)
            ordered.append(dst)

        visit(art / "Main.c")
        inspected = []
        for module in OWNED[1:]:
            path = ROOT / ".lake/build/ir" / Path(module.replace(".", "/")).with_suffix(".c")
            text = path.read_text()
            for forbidden in ("Erased_out", "Classical_choose", "haltingAnswer", "mathematicalSort"):
                assert forbidden not in text, (module, forbidden)
            inspected.append(f"MODULE {module}\n{text}")
        text = (ROOT / ".lake/build/ir/Examples/ObservationFrontend.c").read_text()
        for name in ("direct", "namedProjection", "captured", "dependentValue",
                     "sortThenHead", "retainedSort", "recursiveCaptured"):
            assert "ObservationFrontend_" + name in text, name
        # Selection is supplied by an exact interface equation, not inferred from
        # erasing the mathematical sort. Its generated body must call selection.
        assert "Head_select" in text
        assert "Head_insertion" in text
        (art / "inspection.txt").write_text("\n\n".join(inspected))
        (art / "native-inputs.json").write_text(json.dumps(native_inputs, indent=2) + "\n")

        reusable = {}
        reuse = {"reference": None, "objects": {}}
        if args.reuse_native:
            old = args.reuse_native.resolve()
            assert (old / "PASS").is_file(), "Reuse requires a completed native run"
            assert (old / "toolchain.log").read_text() == toolchain
            old_sources = json.loads((old / "source-inputs.json").read_text())
            for config in ("lean-toolchain", "lakefile.toml", "lake-manifest.json", "flake.lock"):
                assert sources[config] == old_sources[config], config
            old_inputs = json.loads((old / "native-inputs.json").read_text())
            old_outputs = json.loads((old / "outputs.json").read_text())
            old_commands = json.loads((old / "commands.json").read_text())
            for record in old_commands:
                if not re.fullmatch(r"cc-\d+", record["label"]):
                    continue
                command = record["command"]
                assert record["exit"] == 0 and len(command) == 6
                assert command[:3] == ["leanc", "-O2", "-c"] and command[4] == "-o"
                src, obj = Path(command[3]), Path(command[5])
                source_hash = digest(src)
                assert source_hash in old_inputs.values(), str(src)
                reusable[source_hash] = {"source": str(src), "object": str(obj),
                                         "object_sha256": digest(obj), "command": command}
            old_link = next(r for r in old_commands if r["label"] == "link")
            assert old_link["exit"] == 0
            command = old_link["command"]
            assert command[:3] == ["leanc", "-O2", "-o"]
            assert set(command[4:]) == {r["object"] for r in reusable.values()}
            assert digest(old / "run") == old_outputs["run"]
            # The first run recorded executable hashes rather than object hashes.
            # Reproduce that exact executable before trusting its retained objects.
            reference = art / "reference-run"
            run("reference-relink", [*command[:3], str(reference), *command[4:]])
            assert digest(reference) == old_outputs["run"], "Reference executable changed"
            control = reusable[old_outputs["Main.c"]]
            control_obj = art / "control.o"
            run("reference-control", ["leanc", "-O2", "-c", control["source"],
                                      "-o", str(control_obj)])
            assert digest(control_obj) == control["object_sha256"], "Control object changed"
            reuse["reference"] = {
                "artifacts": str(old), "toolchain": toolchain.strip(),
                "configuration_sha256": {c: sources[c] for c in
                    ("lean-toolchain", "lakefile.toml", "lake-manifest.json", "flake.lock")},
                "relinked_executable_sha256": digest(reference),
                "recompiled_control_sha256": digest(control_obj),
                "basis": "Matching pinned compiler/configuration; exact prior executable relink and unchanged control-object recompilation. Original object hashes were not recorded; current object hashes follow these checks.",
            }

        def compile_one(pair):
            i, src = pair
            source_hash = digest(src)
            if previous := reusable.get(source_hash):
                reuse["objects"][str(i)] = dict(previous, current_c=str(src),
                                                c_sha256=source_hash, reused=True)
                return Path(previous["object"])
            obj = art / f"{i}.o"
            run(f"cc-{i}", ["leanc", "-O2", "-c", str(src), "-o", str(obj)])
            reuse["objects"][str(i)] = {
                "current_c": str(src), "c_sha256": source_hash, "object": str(obj),
                "object_sha256": digest(obj), "reused": False}
            return obj

        with ThreadPoolExecutor(max_workers=2) as pool:
            objects = list(pool.map(compile_one, enumerate(ordered)))
        run("link", ["leanc", "-O2", "-o", str(art / "run"), *map(str, objects)])
        for arg, expected in EXPECTED.items():
            assert run("native-" + arg, [str(art / "run"), arg]) == expected
        for path, sha in native_inputs.items():
            assert digest(Path(path)) == sha, path
        for path, sha in sources.items():
            assert digest(ROOT / path) == sha, path
        for record in reuse["objects"].values():
            assert digest(Path(record["object"])) == record["object_sha256"]
        (art / "object-inputs.json").write_text(json.dumps(reuse, indent=2) + "\n")
        (art / "outputs.json").write_text(json.dumps({
            "run": digest(art / "run"), "Main.c": digest(art / "Main.c")}, indent=2) + "\n")
        (art / "PASS").write_text("source policy, focused audit, exact negatives, realization boundary, interpreter/native and C inspection\n")
        count = sum(not r["reused"] for r in reuse["objects"].values())
        print(f"PASS: {len(ordered)} C modules, {count} newly compiled; inputs 7 and 0; evidence {art}")
    finally:
        (art / "commands.json").write_text(json.dumps(records, indent=2) + "\n")


if __name__ == "__main__":
    main()
