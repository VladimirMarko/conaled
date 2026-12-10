#!/usr/bin/env python3
"""Exercise cached selection, measured runs, tie rejection and native tail calls."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import resource
import shutil
import subprocess
import sys
import tempfile
import threading
import time

ROOT = Path(__file__).resolve().parents[1]
EXPECTED = """empty:none;keys/comparisons:old=0/0;cached=0/0;fast=0/0;sort=0/0
singleton:3:3;keys/comparisons:old=0/0;cached=1/0;fast=0/0;sort=0/0
two:1:12;keys/comparisons:old=2/1;cached=2/1;fast=2/1;sort=2/1
increasing:2:13;keys/comparisons:old=4/2;cached=3/2;fast=3/2;sort=6/3
decreasing:0:13;keys/comparisons:old=4/2;cached=3/2;fast=3/2;sort=4/2
ties:17:15;keys/comparisons:old=4/2;cached=3/2;fast=3/2;sort=4/2
duplicates:17:15;keys/comparisons:old=8/4;cached=5/4;fast=5/4;sort=14/7
decoded-tie:17:15;keys/comparisons:old=2/1;cached=2/1;fast=2/1;sort=2/1
big-integers:2:1267650600228229401496703205376;keys/comparisons:old=4/2;cached=3/2;fast=3/2;sort=6/3
"""
STACK_BYTES = 1024 * 1024
LARGE_N = 1_000_000


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def c_body(text, pattern):
    match = re.search(r"LEAN_EXPORT lean_object\* (\w*" + pattern + r")\([^;\n]*\)\{", text)
    if not match:
        raise AssertionError(f"missing C function: {pattern}")
    end, depth = match.end(), 1
    while depth:
        depth += (text[end] == "{") - (text[end] == "}")
        end += 1
    return match.group(1), text[match.start():end]


def stack_limit():
    resource.setrlimit(resource.RLIMIT_STACK, (STACK_BYTES, STACK_BYTES))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))

def check_fast_dispatch(body):
    """Check the pinned C branch structure, with runtime score/list parameters."""
    assert "lean_apply_" not in body, "dispatch must never invoke the score"
    fold = "_Head_Cached_select___redArg("
    assert body.count(fold) == 1
    assert body.count("lean_obj_tag(") == 2
    empty = re.search(r"if \(lean_obj_tag\(\w+\) == 0\)\s*\{([^{}]*)\}", body)
    assert empty and "lean_box(0)" in empty[1] and "return " in empty[1]
    assert fold not in empty[1]
    branches = re.search(
        r"(\w+) = lean_ctor_get\((\w+), 1\);\s*"
        r"if \(lean_obj_tag\(\1\) == 0\)\s*\{([^{}]*)\}\s*else\s*\{([^{}]*)\}", body)
    assert branches, "expected dispatch on the tail of the runtime input"
    singleton, larger = branches[3], branches[4]
    assert fold not in singleton and fold in larger
    head = re.search(r"(\w+) = lean_ctor_get\(" + branches[2] + r", 0\);", singleton)
    assert head
    result = re.search(r"(\w+) = lean_alloc_ctor\(1, 1, 0\);", singleton)
    assert result
    assert f"lean_ctor_set({result[1]}, 0, {head[1]});" in singleton
    assert f"return {result[1]};" in singleton
    assert "lean_dec_ref(" in singleton, "release, rather than invoke, the supplied score"


def main():
    # Direct-Lean private builds can supply the focused closure without asking
    # Lake to rebuild shared package outputs. Their provenance belongs to the caller.
    prebuilt = "--prebuilt" in sys.argv
    if prebuilt:
        sys.argv.remove("--prebuilt")
    if len(sys.argv) > 2:
        raise SystemExit("usage: test-cached-sorting-head.py [--prebuilt] [new-artifact-directory]")
    if len(sys.argv) == 2:
        art = Path(sys.argv[1]).resolve()
        art.mkdir()
    else:
        art = Path(tempfile.mkdtemp(prefix="cached-head-", dir="/tmp/opencode"))
    print(f"Artifacts: {art}", flush=True)
    results = {}
    results_lock = threading.Lock()

    def run(name, command, expected=0, limited=False):
        start = time.monotonic()
        # Lean normally creates a main thread with its own explicit stack size.
        # Use the process main thread so RLIMIT_STACK constrains this test.
        env = {**os.environ, "LEAN_MAIN_USE_THREAD": "0"} if limited else None
        p = subprocess.run(command, cwd=ROOT, capture_output=True, text=True,
                           timeout=300, env=env, preexec_fn=stack_limit if limited else None)
        (art / f"{name}.txt").write_text(p.stdout + p.stderr)
        with results_lock:
            results[name] = {"command": command, "seconds": time.monotonic() - start,
                             "returncode": p.returncode,
                             "stack_bytes": STACK_BYTES if limited else None,
                             "LEAN_MAIN_USE_THREAD": "0" if limited else "inherited"}
            (art / "results.json").write_text(json.dumps(results, indent=2) + "\n")
        if expected is not None and p.returncode != expected:
            raise RuntimeError(f"{name}: exit {p.returncode}\n{p.stdout}{p.stderr}")
        return p.stdout + p.stderr

    paths = subprocess.check_output(
        ["git", "ls-files", "--cached", "--others", "--exclude-standard", "-z"], cwd=ROOT
    ).decode().split("\0")
    inputs = {p: digest(ROOT / p) for p in sorted(set(paths)) if p and
              (p.endswith(".lean") or p in ("lean-toolchain", "lakefile.toml",
               "lake-manifest.json", "flake.lock", "scripts/test-cached-sorting-head.py"))}
    (art / "source-inputs.json").write_text(json.dumps(inputs, indent=2) + "\n")
    (art / "platform.json").write_text(json.dumps({
        "platform": platform.platform(), "machine": platform.machine(),
        "stack_bytes": STACK_BYTES, "large_n": LARGE_N,
        "limited_runs": {"LEAN_MAIN_USE_THREAD": "0"},
    }, indent=2) + "\n")
    run("revision", ["git", "rev-parse", "HEAD"])
    run("toolchain", ["lean", "--version"])
    run("c-compiler", ["leanc", "--version"])
    if not prebuilt:
        run("build", ["lake", "build", "Examples.CachedSortingHead"])
    shutil.copyfile(ROOT / "scripts/cached-sorting-head.lean", art / "Main.lean")
    assert run("interpreted", ["lake", "env", "lean", "-EhasSorry", "--run",
                              str(art / "Main.lean")]) == EXPECTED
    rejected = run("interpreted-wrong", ["lake", "env", "lean", "-EhasSorry", "--run",
                   str(art / "Main.lean"), "wrong"], expected=1)
    assert "ties: expected 17:15, old=17:15, new=99:15, sort=17:15" in rejected
    for seed in (0, 17):
        expected = f"matched:seed={seed};10-size/order-cases;noninjective-tie;counts=ok\n"
        assert run(f"interpreted-generic-{seed}", ["lake", "env", "lean", "-EhasSorry",
                   "--run", str(art / "Main.lean"), "generic", str(seed)]) == expected

    run("emit", ["lake", "env", "lean", "-EhasSorry", f"--root={art}",
                 "-c", str(art / "Main.c"), str(art / "Main.lean")])
    (art / "Modules.lean").write_text("""import Examples.CachedSortingHead
import Lean
run_cmd do
  let e ← Lean.getEnv
  for m in e.header.moduleNames do
    Lean.logInfo m.toString
""")
    modules = run("modules", ["lake", "env", "lean", str(art / "Modules.lean")])
    roots = [ROOT / ".lake/build/ir"] + list((ROOT / ".lake/packages").glob("*/.lake/build/ir"))
    cdir = art / "c"
    cdir.mkdir()
    cinputs, sources = {}, []
    for mod in modules.splitlines():
        if mod.split(".")[0] in ("Init", "Lean", "Std", "Lake"):
            continue
        rel = Path(*mod.split(".")).with_suffix(".c")
        found = [p / rel for p in roots if (p / rel).is_file()]
        if len(found) != 1:
            raise RuntimeError(f"Expected one C source for {mod}: {found}")
        src = found[0]
        cinputs[str(src)] = digest(src)
        dst = cdir / f"{mod}.c"
        shutil.copyfile(src, dst)
        sources.append(dst)
    sources.append(art / "Main.c")

    # Pinned-compiler artifact evidence, separate from mathematical correctness.
    selected = (cdir / "Applications.Sorting.CachedHead.c").read_text()
    worker_name, worker = c_body(selected, r"_List_foldl___at___\w*Head_Cached_select_spec__0___redArg")
    _, step = c_body(selected, r"_Head_Cached_step___redArg")
    _, offer = c_body(selected, r"_Head_Cached_offer___redArg")
    _, closure = c_body(selected, r"_Head_cachedSelection___redArg")
    _, setup = c_body(selected, r"_Head_cachedSelect___redArg")
    _, score = c_body(selected, r"_Head_cachedSelect___redArg___lam__0")
    main_c = (art / "Main.c").read_text()
    _, generic = c_body(main_c, r"_genericCached")
    _, generic_fast = c_body(main_c, r"_genericFast")
    _, fast_setup = c_body(selected, r"_Head_cachedSelectFast___redArg")
    _, fast_dispatch = c_body(selected, r"_Head_Cached_selectFast___redArg")
    baseline_name, baseline = c_body(main_c, r"_List_foldl___at___00baselineCached_spec__0")
    assert "goto _start;" in worker
    assert worker.count(worker_name + "(") == 1, "worker recursively calls itself"
    assert step.count("lean_apply_1(") == 1, "step must evaluate the score once"
    assert offer.count("lean_int_dec_lt(") == 1, "offer must compare the cached keys"
    for forbidden in ("Erased_out", "Classical_choose", "mathematicalSort", "sortingModel"):
        assert forbidden not in selected, forbidden
    for forbidden in ("_Head_insertion", "_Head_pipeline", "DecodedInsertion_sort", "argmin"):
        assert forbidden not in worker + step + offer + closure, forbidden
    assert "lean_alloc_closure" not in worker + step
    assert setup.count("lean_alloc_closure(") == 1, "compose the score once at setup"
    assert score.count("lean_apply_1(") == 2, "apply decoder then key"
    assert "_Head_Cached_select___redArg(" in setup
    assert "_Head_cachedSelect___redArg(" in generic, "inspect the public generic path"
    assert "lean_alloc_closure" in baseline, "baseline must reproduce the old allocation"
    assert "goto _start;" in baseline
    assert baseline.count(baseline_name + "(") == 1
    assert "lean_alloc_ctor" in offer, "update allocation report if compiler changes"
    assert "_Head_cachedSelectFast___redArg(" in generic_fast
    assert "_Head_Cached_selectFast___redArg(" in fast_setup
    check_fast_dispatch(fast_dispatch)
    (art / "inspection.txt").write_text(
        "\n\n".join([generic_fast, fast_setup, fast_dispatch, generic, setup, score,
                     worker, step, offer, closure, baseline]) + "\n")

    # Copy and compile dependency artifacts; never write shared dependency outputs.
    def compile_one(pair):
        i, src = pair
        obj = art / f"{i}.o"
        run(f"cc-{i}", ["leanc", "-O2", "-c", str(src), "-o", str(obj)])
        return obj

    with ThreadPoolExecutor(max_workers=2) as pool:
        objects = list(pool.map(compile_one, enumerate(sources)))
    run("link", ["leanc", "-O2", "-o", str(art / "run"), *map(str, objects)])
    assert run("native", [str(art / "run")]) == EXPECTED
    rejected = run("native-wrong", [str(art / "run"), "wrong"], expected=1)
    assert "ties: expected 17:15, old=17:15, new=99:15, sort=17:15" in rejected
    for seed in (0, 17):
        expected = f"matched:seed={seed};10-size/order-cases;noninjective-tie;counts=ok\n"
        assert run(f"native-generic-{seed}", [str(art / "run"), "generic", str(seed)]) == expected
    large = run("native-large", [str(art / "run"), "large", str(LARGE_N)], limited=True)
    assert re.fullmatch(
        r"large:n=1000000;result=999999:1000009;selection-ns=\d+\n", large), large
    # A bounded diagnostic, not a portable assertion about the old backend's limit.
    run("native-old-limit-probe", [str(art / "run"), "old-large", str(LARGE_N)],
        expected=None, limited=True)
    for src, sha in cinputs.items():
        assert digest(Path(src)) == sha, src
    for src, sha in inputs.items():
        assert digest(ROOT / src) == sha, src
    (art / "c-inputs.json").write_text(json.dumps(cinputs, indent=2) + "\n")
    (art / "results.json").write_text(json.dumps(results, indent=2) + "\n")
    (art / "outputs.json").write_text(json.dumps(
        {str(p.relative_to(art)): digest(p) for p in [*sources, art / "run",
                                                   art / "inspection.txt"]},
        indent=2) + "\n")
    print(f"PASS: 9 cases, old/cached/fast/composed values and counts; interpreter/native; "
          f"wrong-tie rejection; C loop inspection; {LARGE_N} records at {STACK_BYTES} stack bytes; "
          f"{len(sources)} C sources linked")


if __name__ == "__main__":
    main()
