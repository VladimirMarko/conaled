#!/usr/bin/env python3
"""Exercise completed-file save/restart/load through a supplied native runner."""
import argparse
import concurrent.futures
import hashlib
import json
from pathlib import Path
import shutil
import subprocess


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def build_native(executable, artifacts, evidence):
    """Compile the focused import closure into private outputs, never packages."""
    build = artifacts / "native-build"
    build.mkdir()
    commands = evidence.setdefault("build_commands", [])

    def dependency_pins():
        pins = {}
        for package in json.loads(Path("lake-manifest.json").read_text())["packages"]:
            path = Path(".lake/packages") / package["name"]
            revision = subprocess.check_output(
                ["git", "-C", str(path), "rev-parse", "HEAD"], text=True).strip()
            if revision != package["rev"]:
                raise RuntimeError(f"dependency pin mismatch: {package['name']}")
            dirty = subprocess.check_output(
                ["git", "-C", str(path), "status", "--porcelain", "--untracked-files=no"],
                text=True)
            if dirty:
                raise RuntimeError(f"tracked dependency changes: {package['name']}")
            pins[package["name"]] = revision
        return pins

    evidence["dependency_pins"] = dependency_pins()

    def run(command, log):
        with log.open("w") as output:
            result = subprocess.run(command, stdout=output, stderr=subprocess.STDOUT,
                                    timeout=600)
        commands.append({"command": command, "log": str(log), "exit": result.returncode})
        if result.returncode:
            raise RuntimeError(f"command failed; see {log}")

    run(["lake", "build", "Examples.ClosurePersistence"], build / "lake.log")
    main_c = build / "Main.c"
    run(["lake", "env", "lean", "-EhasSorry", "-c", str(main_c),
         "scripts/ClosurePersistenceMain.lean"], build / "main.log")
    inventory = build / "Modules.lean"
    inventory.write_text(
        "import Examples.ClosurePersistence\nimport Lean\n"
        "run_cmd do\n  let e ← Lean.getEnv\n"
        '  for m in e.header.moduleNames do\n    Lean.logInfo ("MODULE " ++ m.toString)\n')
    run(["lake", "env", "lean", str(inventory)], build / "modules.log")
    modules = [line.removeprefix("MODULE ") for line in
               (build / "modules.log").read_text().splitlines() if line.startswith("MODULE ")]
    if "Examples.ClosurePersistence" not in modules:
        raise RuntimeError("Lean module inventory is incomplete")
    roots = [Path(".lake/build/ir")] + sorted(Path(".lake/packages").glob("*/.lake/build/ir"))
    sources = []
    inputs = evidence.setdefault("native_inputs", {})
    local_sources = evidence.setdefault("source_inputs", {})
    for module in modules:
        if module.split(".")[0] in {"Init", "Lean", "Std", "Lake"}:
            continue
        relative = Path(*module.split("."))
        found = [root / relative.with_suffix(".c") for root in roots
                 if (root / relative.with_suffix(".c")).is_file()]
        if len(found) != 1:
            raise RuntimeError(f"expected one generated C source for {module}: {found}")
        source = found[0].resolve()
        inputs[str(source)] = digest(source)
        copied = build / (module + ".c")
        shutil.copyfile(source, copied)
        sources.append(copied)
        local = relative.with_suffix(".lean")
        if local.is_file():
            local_sources[str(local)] = digest(local)
    sources.append(main_c)
    inputs[str(main_c)] = digest(main_c)
    for name in ["scripts/ClosurePersistenceMain.lean", "scripts/test-closure-persistence.py",
                 "lean-toolchain", "lake-manifest.json", "lakefile.toml", "flake.lock"]:
        local_sources[name] = digest(Path(name))
    run(["lean", "--version"], build / "compiler.txt")
    evidence["compiler"] = (build / "compiler.txt").read_text().strip()

    def compile_one(item):
        index, source = item
        obj = build / f"{index}.o"
        run(["leanc", "-O0", "-c", str(source), "-o", str(obj)], build / f"{index}.log")
        return obj

    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        objects = list(pool.map(compile_one, enumerate(sources)))
    executable.parent.mkdir(parents=True, exist_ok=True)
    run(["leanc", "-O0", "-o", str(executable), *map(str, objects)], build / "link.log")
    for name, expected in local_sources.items():
        if digest(Path(name)) != expected:
            raise RuntimeError(f"source changed during native build: {name}")
    for name, expected in inputs.items():
        if digest(Path(name)) != expected:
            raise RuntimeError(f"generated C changed during native build: {name}")
    if dependency_pins() != evidence["dependency_pins"]:
        raise RuntimeError("dependency pins changed during native build")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("executable", type=Path)
    parser.add_argument("artifacts", type=Path, help="new evidence directory")
    parser.add_argument("--build", action="store_true", help="build the focused native runner first")
    args = parser.parse_args()
    executable = args.executable.resolve()
    args.artifacts = args.artifacts.resolve()
    args.artifacts.mkdir(parents=True, exist_ok=False)
    evidence = {
        "executable": str(executable),
        "calls": [],
        "artifacts": {},
        "status": "running",
        "test_script_sha256": digest(Path(__file__)),
    }

    def call(*arguments, expected_exit=0):
        command = [str(executable), *map(str, arguments)]
        result = subprocess.run(command, capture_output=True, text=True, timeout=30)
        evidence["calls"].append({
            "command": command, "exit": result.returncode,
            "stdout": result.stdout, "stderr": result.stderr,
        })
        assert result.returncode == expected_exit, evidence["calls"][-1]
        return result.stdout.strip()

    try:
        if args.build:
            build_native(executable, args.artifacts, evidence)
        evidence["executable_sha256"] = digest(executable)
        # Each call starts and terminates a new OS process. Reload receives only
        # a file path, an argument and budgets, never the producer's fixture name.
        saved = args.artifacts / "caller.bin"
        call("save", "caller", saved)
        evidence["artifacts"][saved.name] = {
            "sha256": digest(saved), "bytes": saved.stat().st_size}
        loaded = call("load", saved, 5, 128, 65536, 1024)
        assert loaded.startswith("ok 28 true "), loaded
        reference = call("invoke", "caller", 5, 128)
        assert loaded == reference, (loaded, reference)
        copied = args.artifacts / "caller-reloaded.bin"
        call("resave", saved, copied)
        assert copied.read_bytes() == saved.read_bytes()

        for name, argument, value, tag in [
            ("caller2", 7, 46, "true"),
            ("swapped", 5, 22, "true"),
            ("reversed", 5, 20, "true"),
            ("shadowed", 5, 12, "true"),
            ("nested", 5, 12, "true"),
            ("tag-false", 5, 28, "false"),
        ]:
            path = args.artifacts / f"{name}.bin"
            call("save", name, path)
            evidence["artifacts"][path.name] = {
                "sha256": digest(path), "bytes": path.stat().st_size}
            actual = call("load", path, argument, 128, 65536, 1024)
            assert actual.startswith(f"ok {value} {tag} "), actual
            assert actual == call("invoke", name, argument, 128)
            if name in {"swapped", "reversed"}:
                assert path.read_bytes() != saved.read_bytes()
            restored = args.artifacts / f"{name}-reloaded.bin"
            call("resave", path, restored)
            assert restored.read_bytes() == path.read_bytes()

        data = saved.read_bytes()
        assert data[:7] == bytes([0x43, 0x43, 1, 1, 0, 5, 1])

        def tree_end(start):
            # Locate a tree boundary in the actual saved prefix grammar. This
            # performs no type reconstruction or primitive admission.
            pending = 1
            cursor = start
            while pending:
                tag = data[cursor]
                cursor += 1
                pending -= 1
                if tag == 0:
                    cursor += 1
                elif tag == 1:
                    pending += 2
                else:
                    raise AssertionError(f"invalid producer tree tag {tag}")
            return cursor

        environment_start = tree_end(7)
        assert tree_end(environment_start) == len(data)
        controls = [
            ("version", data[:2] + bytes([2]) + data[3:], "version"),
            ("primitive", data[:7] + bytes([1, 0, 12, 0, 1]) +
             data[environment_start:], "primitive"),
            ("environment", data[:environment_start] + bytes([0, 1]), "type-mismatch"),
            ("arity", data[:6] + bytes([0, 1]), "malformed"),
            ("malformed", data[:3] + bytes([2]), "malformed"),
            ("truncated", data[:-1], "truncated"),
            ("header", data[:2], "truncated"),
            ("trailing", data + bytes([0]), "trailing"),
        ]
        for name, mutation, expected in controls:
            path = args.artifacts / f"reject-{name}.bin"
            path.write_bytes(mutation)
            evidence["artifacts"][path.name] = {
                "sha256": digest(path), "bytes": path.stat().st_size,
                "mutation_of": digest(saved), "expected_error": expected}
            assert call("load", path, 5, 128, 65536, 1024,
                        expected_exit=2) == f"error {expected}"
        assert call("load", saved, 5, 128, 1, 1024,
                    expected_exit=2) == "error out-of-bounds"
        assert call("load", saved, 5, 128, 65536, 0,
                    expected_exit=2) == "error decode-resource"
        assert call("load", saved, 5, 0, 65536, 1024,
                    expected_exit=3) == "execution-fuel-exhausted"
        evidence["status"] = "passed"
    except BaseException as error:
        evidence["status"] = "failed"
        evidence["failure"] = repr(error)
        raise
    finally:
        (args.artifacts / "evidence.json").write_text(
            json.dumps(evidence, indent=2) + "\n")


if __name__ == "__main__":
    main()
