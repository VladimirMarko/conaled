#!/usr/bin/env python3
"""Private native harness for #795. Preparation never produces timing samples."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import random
import re
import resource
import shutil
import signal
import statistics
import subprocess
import time

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
PINS = ["lean-toolchain", "lakefile.toml", "lake-manifest.json", "flake.lock"]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def save(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n")


def identities():
    paths = subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT).decode().split("\0")
    paths = [ROOT / p for p in paths if p.endswith(".lean") or p in PINS]
    paths += [p for p in HERE.iterdir() if p.suffix in (".lean", ".py", ".md")]
    return {str(p.relative_to(ROOT)): sha(p) for p in sorted(set(paths))}


def run(art, name, command, env=None, expected=0, timeout=600):
    p = subprocess.run(command, cwd=ROOT, env=env, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=timeout)
    (art / f"{name}.log").write_text(p.stdout + p.stderr)
    save(art / f"{name}.command.json", {"command": list(map(str, command)), "exit": p.returncode})
    if p.returncode != expected:
        raise RuntimeError(f"{name}: exit {p.returncode}; see {art / (name + '.log')}")
    return p.stdout


def lean_env(art):
    env = os.environ.copy()
    paths = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT, text=True).strip()
    env["LEAN_PATH"] = str(art) + ":" + paths
    return env


def audit_source():
    return """import Trial
import Lean.Util.CollectAxioms
import Lean.DeclarationRange
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    let some index := env.getModuleIdxFor? name | continue
    if env.header.moduleNames[index.toNat]! != `Trial then continue
    if info.isUnsafe then
      if (declRangeExt.find? env name).isSome then
        throwError "User-written unsafe declaration: {name}"
      continue
    count := count + 1
    for ax in ← Lean.collectAxioms name do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Forbidden axiom {ax} in {name}"
  unless count > 0 do throwError "Empty audit"
  logInfo m!"Audited {count} safe declarations"
"""


def prepare(art):
    art.mkdir()
    before = identities()
    save(art / "source-inputs.json", before)
    run(art, "head", ["git", "rev-parse", "HEAD"])
    run(art, "toolchain", ["lean", "--version"])
    prefix = Path(run(art, "lean-prefix", ["lean", "--print-prefix"]).strip())
    compiler_inputs = [prefix / "bin/lean", prefix / "bin/leanc",
                       prefix / "include/lean/lean.h", prefix / "include/lean/config.h"]
    compiler_inputs += sorted((prefix / "lib/lean").glob("*.a"))
    save(art / "compiler-inputs.json",
         {str(p): {"sha256": sha(p), "bytes": p.stat().st_size}
          for p in compiler_inputs if p.is_file()})
    run(art, "native-compiler", ["cc", "--version"])
    run(art, "build", ["lake", "build", "Examples.StackRealization",
        "Examples.RelationalRealization", "Examples.RecursiveCarrierComparison",
        "Examples.SortingHead", "Examples.CachedSortingHead"])
    env = lean_env(art)
    for mod in ("Trial", "Main"):
        run(art, "emit-" + mod, ["lean", "-EhasSorry", f"--root={HERE}",
            "-o", str(art / f"{mod}.olean"), "-c", str(art / f"{mod}.c"),
            str(HERE / f"{mod}.lean")], env=env)
    (art / "Audit.lean").write_text(audit_source())
    run(art, "audit", ["lean", "-EhasSorry", str(art / "Audit.lean")], env=env)
    roots = [ROOT / ".lake/build/ir"] + list((ROOT / ".lake/packages").glob("*/.lake/build/ir"))
    seen, ordered = set(), []

    def visit(path):
        path = path.resolve()
        if path in seen:
            return
        seen.add(path)
        imports = next(line for line in path.read_text().splitlines() if line.startswith("// Imports:"))
        for mod in re.findall(r"\bimport (?:all )?([A-Za-z0-9_.]+)", imports):
            if mod.split(".")[0] in ("Init", "Lean", "Std", "Lake"):
                continue
            candidates = ([art / f"{mod}.c"] if mod == "Trial" else
                          [p / Path(*mod.split(".")).with_suffix(".c") for p in roots])
            found = [p for p in candidates if p.is_file()]
            if len(found) != 1:
                raise RuntimeError(f"C import {mod}: {found}")
            visit(found[0])
        ordered.append(path)

    visit(art / "Main.c")
    inputs = {str(p): sha(p) for p in ordered}
    save(art / "native-inputs.json", inputs)
    print(f"Preparing {len(ordered)} C translation units; timings disabled", flush=True)
    # Copy external generated sources: native compilation never writes dependency outputs.
    cdir = art / "c"
    cdir.mkdir()
    for i, path in enumerate(ordered):
        (cdir / f"{i}.c").write_bytes(path.read_bytes())

    def compile_one(i):
        obj = art / f"{i}.o"
        run(art, f"cc-{i}", ["leanc", "-O2", "-c", str(cdir / f"{i}.c"), "-o", str(obj)])
        return obj

    with ThreadPoolExecutor(max_workers=2) as pool:
        objects = list(pool.map(compile_one, range(len(ordered))))
    run(art, "link", ["leanc", "-O2", "-o", str(art / "run"), *map(str, objects)])
    if before != identities() or inputs != {p: sha(Path(p)) for p in inputs}:
        raise RuntimeError("inputs changed during preparation")
    save(art / "artifacts.json", {p.name: {"sha256": sha(p), "bytes": p.stat().st_size}
                                for p in [art / "Trial.c", art / "Main.c", art / "run", *objects]})
    inspect(art)
    print(f"PREPARED {art}; no application timing samples", flush=True)


def inspect(art):
    paths = [ROOT / ".lake/build/ir/Applications/Stack/Realization.c",
             ROOT / ".lake/build/ir/Applications/Stack/Machine.c",
             ROOT / ".lake/build/ir/FirstOrder.c",
             ROOT / ".lake/build/ir/SquareKit/STLCRelations.c",
             ROOT / ".lake/build/ir/Compiler.c",
             ROOT / ".lake/build/ir/SquareKit/ExecutableSquareCompiler.c",
             ROOT / ".lake/build/ir/SquareKit/ExecutableFunction.c",
             art / "Trial.c", art / "Main.c"]
    report = {}
    for path in paths:
        if not path.exists():
            report[str(path)] = {"unavailable": True}
            continue
        text = path.read_text()
        report[str(path)] = {"sha256": sha(path), "bytes": path.stat().st_size,
            "closure_allocation_sites": len(re.findall(r"\blean_alloc_closure\(", text)),
            "constructor_allocation_sites": len(re.findall(r"\blean_alloc_ctor\(", text)),
            "erased_out_references": text.count("Erased_out"),
            "choice_references": text.count("Classical_choose")}
    save(art / "inspection.json", report)


def interval_mul(a, b):
    ps = [x*y for x in a for y in b]
    return [min(ps), max(ps)]


def capture_expected(c, box):
    def f(x):
        prod = interval_mul(x, x)
        return [prod[0]+c, prod[1]+c+1]
    return f(f(box))


def rows(n, shape):
    return [(10 + (i if shape == 0 else n-i if shape == 1 else 7 if shape == 2
                   else (i*1103515245+12345) % 97), i) for i in range(n)]


def key(x, expensive, big):
    if expensive:
        for _ in range(64):
            x = (x*1664525+1013904223) % 2147483647
    return x + (2**128 if big else 0)


def validate(cell, out, full=True, apps=None, offset=10):
    family, arm, n, shape, expensive, big, batch = cell
    if apps is None:
        apps = 10000 if family in ("stack", "capture", "composition", "carriers") else 1
    if family == "stack":
        assert out["result"] == [n+7, 99], out
        assert out["checksum"] == sum(i+n+99 for i in range(apps)), out
        # compileVar here emits SND; each source inc appends INC.
        assert out["listing"] == ["SND"] + ["INC"] * n, out
    elif family == "capture":
        expected = capture_expected(n, [-1, 2])
        assert list(map(Fraction, out["result"])) == expected, out
        assert list(map(Fraction, out["reversed"])) == capture_expected(n, [2, -1]), out
        assert Fraction(out["checksum"]) == sum(expected)*apps, out
    elif family == "composition":
        assert list(map(Fraction, out["result"])) == [n-1, n+2], out
        assert Fraction(out["checksum"]) == (2*n+1)*apps, out
    elif family == "carriers":
        assert out["result"] == [str(2*n+5), "true"], out
        assert out["checksum"] == sum(2*n+i+1 for i in range(apps)), out
    elif family == "components":
        xs = rows(n,shape)
        expected = sum(r[0]-offset if arm == "decode" else
                       key(r[0]-offset,expensive,big) for r in xs)*apps
        assert int(out["checksum"]) == expected, out
    else:
        xs = rows(n, shape)
        ys = sorted(xs, key=lambda r: -key(r[0]-offset, expensive, big))
        expected = list(map(str, ys[0])) if ys else None
        assert out["result"] == expected, (cell, out, expected)
        if family == "reuse":
            if full:
                assert out["sorted"] == [list(map(str, r)) for r in ys], cell
            assert int(out["checksum"]) == apps*batch*((ys[0][0] if ys else 0)+sum(a+b for a,b in ys))
        else:
            assert int(out["checksum"]) == apps*(sum(ys[0]) if ys else 0)


def cells(profile):
    sizes = [0, 1, 8, 32, 128] if profile == "full" else [0, 8]
    for family in ("stack", "composition"):
        for n in sizes:
            for arm in (["direct", "erased", "indexed", "original"] if family == "stack"
                        else ["direct", "erased", "indexed"]):
                yield (family, arm, n, 0, False, False, 1000)
    for n in ([0, 1, 7] if profile == "full" else [1]):
        for arm in ("direct", "erased", "indexed"):
            yield ("capture", arm, n, 0, False, False, 1000)
    for family in ("selection", "reuse"):
        ns = ([0, 1, 16, 256, 4096, 65536] if family == "selection" else [16, 256, 4096])
        for n in (ns if profile == "full" else [16]):
            for shape in range(4):
                for expensive in ([False, True] if profile == "full" else [False]):
                    for big in ([False, True] if profile == "full" else [False]):
                        for batch in ([1,16,256] if family == "reuse" and profile == "full" else [1]):
                            arms = ["direct", "erased", "indexed", "select"] if family == "selection" else ["sort", "select-sort"]
                            for arm in arms:
                                yield (family, arm, n, shape, expensive, big, batch)


def command(art, cell, mode):
    family, arm, n, shape, expensive, big, batch = cell
    return [str(art / "run"), family, arm, str(n), str(shape),
            str(int(expensive)), str(int(big)), str(batch), mode,
            "10000" if family in ("stack","capture","composition","carriers") else "1", "10"]


def check(art):
    outputs = []
    for i, cell in enumerate(cells("short")):
        out = json.loads(run(art, f"check-{i}", command(art, cell, "check"), timeout=120))
        validate(cell, out)
        outputs.append({"cell": cell, "output": out})
    for n,x in [(7,5), (3,8)]:
        out = json.loads(run(art, f"bridge-{n}-{x}",
            [str(art / "run"), "bridge", "bridge", str(n), str(x)]))
        assert out == {"family":"bridge", "captured":[str(n+x),"true"],
            "primitive":[str(n+x),"true"], "twice":2*n+x, "decoder":n+x,
            "left":10, "right":21, "let":98}, out
    save(art / "correctness.json", outputs)
    print(f"PASS {len(outputs)} matched cells and two recursive-carrier inputs; clocks disabled")


def host():
    return {"load": os.getloadavg(), "kernel": os.uname().release,
            "cpuinfo": Path("/proc/cpuinfo").read_text(),
            "meminfo": Path("/proc/meminfo").read_text(),
            "processes": subprocess.check_output(["ps", "-eo", "pid,comm,args"], text=True)}


def limit():
    resource.setrlimit(resource.RLIMIT_AS, (8*1024**3, 8*1024**3))


def isolated_process(cmd, timeout=120):
    """Bound the whole native process group, including GNU time's child."""
    p = subprocess.Popen(cmd, cwd=ROOT, stdout=subprocess.PIPE,
                         stderr=subprocess.PIPE, text=True,
                         preexec_fn=limit, start_new_session=True)
    timed_out = False
    try:
        try:
            stdout, stderr = p.communicate(timeout=timeout)
        except subprocess.TimeoutExpired:
            timed_out = True
            os.killpg(p.pid, signal.SIGKILL)
            stdout, stderr = p.communicate()
    except BaseException:
        try:
            os.killpg(p.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        p.communicate()
        raise
    return p.returncode, stdout, stderr, timed_out


def bind_harness(art):
    """Explicitly bind harness/docs changes; Lean and pinned inputs must match."""
    original = json.loads((art / "source-inputs.json").read_text())
    current = identities()
    changed = sorted(p for p in original.keys() | current.keys()
                     if original.get(p) != current.get(p))
    if not changed or any(not p.startswith("experiments/realization-costs/") or
                          Path(p).suffix not in (".py", ".md") for p in changed):
        raise RuntimeError(f"expected harness/documentation-only changes, found {changed}")
    artifacts = json.loads((art / "artifacts.json").read_text())
    if any(sha(art / name) != data["sha256"] for name, data in artifacts.items()):
        raise RuntimeError("prepared artifact changed")
    binding = art / "harness-binding.json"
    if binding.exists():
        previous = binding.with_name("harness-binding-" + sha(binding) + ".json")
        if not previous.exists():
            previous.write_bytes(binding.read_bytes())
    save(binding, {"changed":changed, "original":original,
          "current":current, "artifacts_receipt_sha256":sha(art / "artifacts.json"),
          "reason":"explicit harness/documentation binding; all Lean/pinned inputs unchanged"})


def measure(art, profile, window):
    original = json.loads((art / "source-inputs.json").read_text())
    current = identities()
    if original != current:
        binding = json.loads((art / "harness-binding.json").read_text())
        if binding["original"] != original or binding["current"] != current:
            raise RuntimeError("source identity changed; prepare or explicitly bind a runner-only correction")
    artifacts = json.loads((art / "artifacts.json").read_text())
    if any(sha(art / name) != data["sha256"] for name, data in artifacts.items()):
        raise RuntimeError("prepared artifact changed")
    timer = shutil.which("time")
    if timer is None:
        raise RuntimeError("GNU time is required for per-process peak RSS")
    samples = art / f"samples-{profile}.jsonl"
    if samples.exists():
        raise RuntimeError("refusing to overwrite samples")
    save(art / f"window-{profile}.json", {"authorization": window, "before": host(),
         "profile": profile, "partial": profile != "full", "protocol_sha256": sha(HERE / "Protocol.md"),
         "allocation": "unavailable; peak RSS is not allocated bytes"})
    groups = {}
    for cell in cells(profile):
        groups.setdefault(cell[:1]+cell[2:], []).append(cell)
    with samples.open("w") as log:
        for group_index, group in enumerate(groups.values()):
            for rep in range(-2,9):
                rotation = (rep+2) % len(group)
                for cell in group[rotation:]+group[:rotation]:
                    rss_file = art / f"rss-{profile}-{group_index}-{rep}-{cell[1]}.txt"
                    cmd = [timer, "-f", "%M", "-o", str(rss_file),
                           *command(art, cell, "measure")]
                    # BOOTTIME includes suspend, MONOTONIC does not on Linux.
                    b0 = time.clock_gettime(time.CLOCK_BOOTTIME)
                    m0 = time.monotonic()
                    record = {"cell": cell, "repetition": rep, "warmup": rep < 0, "command": cmd}
                    try:
                        exit_code, stdout, stderr, timed_out = isolated_process(cmd)
                        if timed_out:
                            record["timeout"] = True
                        record.update(exit=exit_code, stdout=stdout, stderr=stderr)
                        if rss_file.exists():
                            record["rss_raw"] = rss_file.read_text()
                            if record["rss_raw"].strip().isdigit():
                                record["peak_rss_kib"] = int(record["rss_raw"])
                        if exit_code == 0:
                            out = json.loads(stdout)
                            validate(cell, out, full=False)
                            record["output"] = out
                        else:
                            record["invalid"] = "process failure or timeout"
                    except BaseException as error:
                        record["invalid"] = f"{type(error).__name__}: {error}"
                        raise
                    finally:
                        suspended = (time.clock_gettime(time.CLOCK_BOOTTIME)-b0) - (time.monotonic()-m0)
                        record["suspend_gap_seconds"] = suspended
                        if suspended > 0.1:
                            record["invalid"] = "host suspension"
                        log.write(json.dumps(record)+"\n")
                        log.flush()
                        os.fsync(log.fileno())
    save(art / f"host-after-{profile}.json", host())
    summarize(samples)


def summarize(samples):
    groups = {}
    paired = {}
    for line in samples.read_text().splitlines():
        row = json.loads(line)
        if row["warmup"] or "invalid" in row or "output" not in row:
            continue
        for metric in ("setup_ns", "apply_ns"):
            if metric in row["output"]:
                groups.setdefault((tuple(row["cell"]), metric), []).append(row["output"][metric])
                cell = row["cell"]
                paired.setdefault((tuple(cell[:1]+cell[2:]), metric), {}).setdefault(
                    cell[1], {})[row["repetition"]] = row["output"][metric]
    result = []
    for (cell, metric), values in groups.items():
        median = statistics.median(values)
        result.append({"cell":cell, "metric":metric, "samples":values,
            "median":median, "min":min(values), "max":max(values),
            "mad":statistics.median(abs(v-median) for v in values),
            "resolution_limited":median < 10_000_000})
    save(samples.with_suffix(".summary.json"), result)
    ratios = []
    rng = random.Random(795)
    for (workload, metric), arms in paired.items():
        baseline = "sort" if workload[0] == "reuse" else "direct"
        for arm, observations in arms.items():
            if arm == baseline or baseline not in arms:
                continue
            values = [v / arms[baseline][rep] for rep, v in sorted(observations.items())
                      if rep in arms[baseline] and arms[baseline][rep] > 0]
            if not values:
                continue
            boots = sorted(statistics.median(rng.choices(values, k=len(values))) for _ in range(10000))
            ratios.append({"workload":workload, "metric":metric, "arm":arm, "baseline":baseline,
                "paired_ratios":values, "median":statistics.median(values),
                "descriptive_95_percent":[boots[249], boots[9749]], "pairs":len(values)})
    save(samples.with_suffix(".ratios.json"), ratios)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["prepare","check","inspect","measure","bind-harness"])
    parser.add_argument("artifacts", type=Path)
    parser.add_argument("--profile", choices=["short","full"], default="short")
    parser.add_argument("--window", help="root's explicit quiet-window authorization")
    args = parser.parse_args()
    art = args.artifacts.resolve()
    if args.action == "measure":
        if not args.window:
            parser.error("measurement requires --window from root")
        def interrupted(_signum, _frame):
            raise KeyboardInterrupt("measurement interrupted")
        signal.signal(signal.SIGTERM, interrupted)
        measure(art, args.profile, args.window)
    else:
        {"prepare":prepare, "check":check, "inspect":inspect,
         "bind-harness":bind_harness}[args.action](art)


if __name__ == "__main__":
    main()
