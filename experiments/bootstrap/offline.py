"""Compile archived package sources for the isolated bootstrap drill only."""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from pathlib import Path
import json
import os
import subprocess
import sys

PROJECT = Path("/project")
PACKAGES = Path("/packages")
TOOL = Path("/tool")
LEAN = TOOL / "bin/lean"
OUTPUT = Path(".lake/build/lib/lean")


def dependencies(roots):
    modules = (PROJECT / "experiments/bootstrap/modules.txt").read_text().splitlines()
    selected = {PROJECT / (m.replace(".", "/") + ".lean") for m in modules}
    pending = sorted(selected)
    env = {"LEAN_SRC_PATH": os.pathsep.join(map(str, [PROJECT, *roots]))}
    graph = {}
    seen = set()
    while pending:
        path = pending.pop()
        if path in seen or path.is_relative_to(TOOL):
            continue
        if path not in selected and not any(path.is_relative_to(root) for root in roots):
            sys.exit(f"Unexpected source outside the inventory: {path}")
        seen.add(path)
        imports = subprocess.check_output([LEAN, "--src-deps", path], env=env, text=True)
        sources = {Path(line).resolve() for line in imports.splitlines()}
        pending.extend(sources)
        if path not in selected:
            if not sources.isdisjoint(selected):
                sys.exit(f"Package imports project code: {path}")
            graph[path] = {p for p in sources if p.is_relative_to(PACKAGES)}
    return graph


def compile_source(path, env):
    name, *parts = path.relative_to(PACKAGES).parts
    relative = Path(*parts)
    root = PACKAGES / name
    output = root / OUTPUT / relative.with_suffix(".olean")
    output.parent.mkdir(parents=True, exist_ok=True)
    flags = ["-DautoImplicit=false", "-DmaxSynthPendingDepth=3"] if name == "mathlib" else []
    subprocess.run([LEAN, "-j1", "-EhasSorry", *flags, "-o", output, relative],
                   cwd=root, env=env, check=True)


def main():
    os.chdir("/work")
    manifest = json.loads((PROJECT / "lake-manifest.json").read_text())
    roots = [PACKAGES / p["name"] for p in reversed(manifest["packages"])]
    for root in roots:
        if not root.is_dir() or (root / ".lake").exists():
            sys.exit(f"Expected a fresh package source tree: {root}")
    graph = dependencies(roots)
    for root in roots:
        print(root.name, sum(p.is_relative_to(root) for p in graph), flush=True)
    env = {"LEAN_PATH": os.pathsep.join(str(p / OUTPUT) for p in roots)}
    order = TopologicalSorter(graph)
    order.prepare()
    running = {}
    queue = []
    with ThreadPoolExecutor(max_workers=2) as workers:
        while order.is_active():
            queue.extend(order.get_ready())
            while queue and len(running) < 2:
                module = queue.pop()
                running[workers.submit(compile_source, module, env)] = module
            done, _ = wait(running, return_when=FIRST_COMPLETED)
            for job in done:
                job.result()
                order.done(running.pop(job))
    print("Built", len(graph), "package modules", flush=True)


if __name__ == "__main__":
    main()
