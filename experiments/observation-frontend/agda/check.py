#!/usr/bin/env python3
"""Execute the pinned Felix/Agda comparison; retain every backend cell."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import time
import urllib.request

ROOT = Path(__file__).resolve().parents[3]
PIN = "github:NixOS/nixpkgs/26f4107e47e3ad0ffd0db220469ba83b6f6d96e8"
FELIX = "6f36d28097db7ea5f5df3263db3e8be08f74e490"
CASES = {
    "first": ("Comma", "firstResult", "8"),
    "second": ("Comma", "secondResult", "8"),
    "horizontal": ("Comma", "horizontalResult", "9"),
    "vertical": ("Comma", "verticalResult", "8"),
    "safe-erased": ("Erased", "erasedResult", "8"),
    "assumed-first": ("Control", "firstControl", None),
    "assumed-second": ("Control", "secondControl", None),
    "optimized": ("Control", "optimizedControl", "8"),
    "named": ("Control", "namedControl", None),
    "assumed-erased": ("Control", "erasedControl", "8"),
    "foreign": ("Control", "externalControl", "8"),
}

def classify(backend, label, result):
    expected = CASES[label][2]
    diagnostic = (result["stdout"] + result["stderr"]).lower()
    if expected is not None:
        matched = result["exit"] == 0 and result["stdout"] == expected
    elif label == "assumed-second":
        matched = result["exit"] != 0 and (
            "postulate" in diagnostic or
            (backend == "js" and "is not a function" in diagnostic
             and "runner.js" in diagnostic and "felix.laws.js" not in diagnostic))
    else:
        matched = (result["exit"] == 0 and result["stdout"] == "8") or (
            result["exit"] != 0 and "postulate" in diagnostic)
    result["matches_case_expectation"] = matched
    result["status"] = "executed success" if result["exit"] == 0 else "executed failure"
    return result


def replay(source, art):
    """Rerun existing artifacts; retain original generation and execution evidence."""
    art.mkdir()
    hashes = json.loads((source / "sources-and-generated.json").read_text())
    assert all(hashlib.sha256((source / p).read_bytes()).hexdigest() == h
               for p, h in hashes.items()), "Generated artifacts changed"
    for name in ("Comma", "Erased", "Control"):
        assert (source / "source" / (name + ".agda")).read_bytes() == (
            Path(__file__).parent / (name + ".agda")).read_bytes()
    records = json.loads((source / "commands.json").read_text())
    matrix, commands, binaries = {}, [], {}
    for backend in ("ghc", "ghc-strict-data", "ghc-strict", "js"):
        results = {}
        for label in CASES:
            old = next(r for r in records if r["label"] == backend + "-" + label)
            command = old["command"]
            executable = Path(command[0])
            binaries[str(executable)] = hashlib.sha256(executable.read_bytes()).hexdigest()
            env = dict(os.environ, NODE_PATH=old["node_path"]) if old["node_path"] else None
            start = time.monotonic()
            p = subprocess.run(command, cwd=old["cwd"], env=env, text=True,
                               capture_output=True, timeout=600)
            (art / (old["label"] + ".log")).write_text(p.stdout + p.stderr)
            commands.append(dict(old, exit=p.returncode, seconds=time.monotonic() - start))
            results[label] = classify(backend, label, dict(
                exit=p.returncode, stdout=p.stdout.strip(), stderr=p.stderr.strip()))
        matrix[backend] = dict(status="executed", results=results)
    (art / "commands.json").write_text(json.dumps(commands, indent=2) + "\n")
    (art / "matrix.json").write_text(json.dumps(matrix, indent=2) + "\n")
    (art / "inputs.json").write_text(json.dumps(dict(
        generated_artifacts=str(source), hashes=hashes, binaries=binaries), indent=2) + "\n")
    shutil.copyfile(__file__, art / "check.py")
    print(json.dumps(matrix, indent=2))
    return all(r["matches_case_expectation"] for c in matrix.values() for r in c["results"].values())


def main():
    art = Path(sys.argv[1]).resolve()
    art.mkdir()
    records = []

    def run(label, command, cwd=ROOT, required=True, env=None):
        start = time.monotonic()
        p = subprocess.run(command, cwd=cwd, env=env, text=True, capture_output=True, timeout=600)
        (art / f"{label}.log").write_text(p.stdout + p.stderr)
        records.append(dict(label=label, command=list(map(str, command)),
                             cwd=str(cwd), exit=p.returncode,
                             node_path=env.get("NODE_PATH") if env else None,
                            seconds=time.monotonic() - start))
        (art / "commands.json").write_text(json.dumps(records, indent=2) + "\n")
        if required and p.returncode:
            raise RuntimeError(f"{label}: exit {p.returncode}; see {art}/{label}.log")
        return p

    agda_expr = (f'(builtins.getFlake "{PIN}").legacyPackages.x86_64-linux.'
                 'agda.withPackages (p: [p.standard-library])')
    agda = run("nix-agda", ["nix", "build", "--no-link", "--print-out-paths",
                           "--impure", "--expr", agda_expr]).stdout.strip() + "/bin/agda"
    ghc = run("nix-ghc", ["nix", "build", "--no-link", "--print-out-paths",
                         PIN + "#ghc"]).stdout.strip() + "/bin/ghc"
    node = shutil.which("node")
    run("agda-version", [agda, "--version"])
    run("ghc-version", [ghc, "--version"])
    if node:
        run("node-version", [node, "--version"])
    archive = art / "felix.tar.gz"
    urllib.request.urlretrieve(f"https://codeload.github.com/conal/felix/tar.gz/{FELIX}", archive)
    with tarfile.open(archive) as tar:
        tar.extractall(art, filter="data")
    felix = art / f"felix-{FELIX}" / "src"
    src = art / "source"
    src.mkdir()
    for name in ("Comma", "Erased", "Control"):
        shutil.copyfile(Path(__file__).parent / f"{name}.agda", src / f"{name}.agda")
    common = [agda, "-l", "standard-library", "-i", str(src), "-i", str(felix)]
    run("safe-core", common + ["--safe", str(src / "Comma.agda")])
    run("safe-erasure", common + ["--safe", str(src / "Erased.agda")])
    run("assumed-core", common + [str(src / "Control.agda")])
    # The demanded erased field is rejected by relevance checking, not at runtime.
    negative = src / "DemandErased.agda"
    negative.write_text("""{-# OPTIONS --without-K --erasure #-}
module DemandErased where
open import Data.Nat using (ℕ)
open import Erased
bad : ErasedSquare → ℕ
bad s = ErasedSquare.f₂ s 7
""")
    p = run("demand-erased", common + [str(negative)], required=False)
    assert p.returncode and "erased" in (p.stdout + p.stderr).lower()
    p = run("assumptions-not-safe", common + ["--safe", str(src / "Control.agda")], required=False)
    rejection = (p.stdout + p.stderr).lower()
    assert p.returncode and ("postulate" in rejection or "compile pragma not allowed" in rejection)
    matrix = {}
    for backend, flags in (
        ("ghc", []), ("ghc-strict-data", ["--ghc-strict-data"]),
        ("ghc-strict", ["--ghc-strict"]), ("js", ["--js"])):
        out = art / backend
        out.mkdir()
        if backend == "js" and not node:
            matrix[backend] = {"status": "unverified: node unavailable"}
            continue
        mode = ["--js", "--no-main"] if backend == "js" else [
            "--compile", "--ghc-dont-call-ghc", "--no-main", *flags]
        p = run(backend + "-generate", common + mode + [
            "--compile-dir=" + str(out), str(src / "Control.agda")], required=False)
        if p.returncode:
            matrix[backend] = {"status": "unverified: backend generation failed"}
            continue
        if backend != "js":
            names = {}
            for label, (module, field, _) in CASES.items():
                text = (out / "MAlonzo" / "Code" / f"{module}.hs").read_text()
                match = re.search(r"^([a-zA-Z0-9_]*" + field + r"_\d+) ::", text, re.M)
                assert match, (module, field)
                names[label] = module + "." + match.group(1)
            runner = out / "Runner.hs"
            runner.write_text(
                "module Main where\nimport System.Environment (getArgs)\n" +
                "".join(f"import qualified MAlonzo.Code.{m} as {m}\n"
                        for m in ("Comma", "Erased", "Control")) +
                "main = do\n  [name] <- getArgs\n  case name of\n" +
                "".join(f'    "{label}" -> print ({symbol} 7 :: Integer)\n'
                        for label, symbol in names.items()) +
                '    _ -> error "unknown case"\n')
            run(backend + "-link", [ghc, "-O1", "-i" + str(out),
                                    "-outputdir", str(out / "objects"),
                                    str(runner), "-o", str(out / "run")])
            invoke = [str(out / "run")]
        else:
            runner = out / "runner.js"
            runner.write_text(
                "const cases = " + json.dumps({label: [m, f] for label, (m, f, _) in CASES.items()}) +
                ";\nconst [m,f] = cases[process.argv[2]];\n"
                "const value = require('./jAgda.' + m + '.js')[f](7n);\n"
                "console.log(String(value));\n")
            invoke = [node, str(runner)]
        results = {}
        env = dict(os.environ, NODE_PATH=str(out)) if backend == "js" else None
        for label, (_, _, expected) in CASES.items():
            p = run(backend + "-" + label, invoke + [label], required=False, env=env)
            text = p.stdout.strip()
            results[label] = {"exit": p.returncode, "stdout": text,
                              "stderr": p.stderr.strip()}
            matrix[backend] = {"status": "executing", "results": results}
            (art / "matrix.json").write_text(json.dumps(matrix, indent=2) + "\n")
            classify(backend, label, results[label])
        matrix[backend] = {"status": "executed", "results": results}
        (art / "matrix.json").write_text(json.dumps(matrix, indent=2) + "\n")
    generated = sorted(p for p in art.rglob("*") if p.suffix in (".hs", ".js", ".agda"))
    hashes = {str(p.relative_to(art)): hashlib.sha256(p.read_bytes()).hexdigest()
              for p in generated}
    hashes["felix.tar.gz"] = hashlib.sha256(archive.read_bytes()).hexdigest()
    (art / "sources-and-generated.json").write_text(json.dumps(hashes, indent=2) + "\n")
    (art / "matrix.json").write_text(json.dumps(matrix, indent=2) + "\n")
    shutil.copyfile(__file__, art / "check.py")
    print(json.dumps(matrix, indent=2))
    return all(cell["status"] == "executed" and all(
        r["matches_case_expectation"] for r in cell["results"].values()) for cell in matrix.values())


if __name__ == "__main__":
    if len(sys.argv) == 4 and sys.argv[1] == "--replay":
        ok = replay(Path(sys.argv[2]).resolve(), Path(sys.argv[3]).resolve())
    else:
        ok = main()
    # A collected executed failure is distinct from an unavailable/unexecuted
    # backend. Keep the nonzero overall status when a case misses its value.
    sys.exit(0 if ok else 1)
