"""Linux. Run from the repository root in lake env after building the replay imports."""
import argparse
import os
from pathlib import Path
import runpy
import tempfile

from measurement import Limits, run_attempt

SCRIPTS = Path(__file__).resolve().parent
PREVIOUS = runpy.run_path("scripts/benchmark-prepared.py")
DATA = Path("experiments/interpretations")
SHARED = DATA / "sharing"
NAMES = ("source", "routes", "target", "models")
FLIP = "0:0:0:2:2:2:1:1:1"
FIXED = "0:0:0:1:1:1:2:2:2"


def inputs(root, case):
    if case in ("short", "edit"):
        proofs = root / "spin.proofs"
        before, after = PREVIOUS["sample"]("proofs", case == "edit")
        proofs.write_text(after if case == "edit" else before)
        return [DATA / "spin.maps", proofs], ["goal", "test"]
    ext = ".paths" if case in ("parts", "combined") else ".rows"
    files = [SHARED / (key + ext) for key in NAMES]
    if case == "combined":
        combined = root / "combined.paths"
        combined.write_bytes(b"".join(f.read_bytes() for f in files))
        files = [combined]
    second = "fixedBack"
    if case in ("one", "three"):
        files.append(SHARED / "alternate.rows")
    if case == "one":
        combined = root / "repair"
        text = "".join(f.read_text() for f in files)
        text = text.replace("law fixedBack\n", "law fixedAgain\n")
        combined.write_text(text.replace("send twiceBack fixedBack", "send twiceBack fixedAgain", 1))
        files = [combined]
        second = "fixedAgain"
    queries = ["forward", "move", "goal", "test", "flipBack:stopped", FLIP,
               "reverse", "move", "goal", "test", second + ":stopped", FIXED]
    if case == "three":
        queries += ["third", "move", "goal", "test", "alternate:stopped", FLIP]
    return files, queries


def commands(case, files, queries, route):
    shared = case not in ("short", "edit")
    tool = SCRIPTS / ("Shared.lean" if shared else "Derive.lean")
    if route == "reuse":
        for i, path in enumerate(files):
            if shared:
                yield "PreparedInput" + str(i), [tool, path, "--", "prepare", str(i)]
            else:
                key = ("maps", "proofs")[i]
                yield "Prepared" + key.title(), [tool, "prepare-characters", key, path]
    yield "Rows", [tool, *files, *(["--"] if shared else []), route, *queries]


def run(root, tag, cmd):
    env = dict(os.environ, LEAN_PATH=str(root) + os.pathsep + os.environ["LEAN_PATH"])
    return run_attempt(list(map(str, cmd)), cwd=Path.cwd(), prefix=root / tag, env=env,
                       limits=Limits(wall=90, cpu=(45, 46), output_bytes=32 * 1024**2))


def lean_rejection(result):
    return (result["status"] == "nonzero" and result["returncode"] == 1
            and result["cleanup"] == "confirmed" and result["output"] == "complete"
            and result["publication"] == "confirmed")


def require(result):
    if not result["success"]:
        report = (result.get("stdout") or "") + "\n" + (result.get("stderr") or "")
        errors = [line for line in report.splitlines() if "error:" in line]
        raise RuntimeError((result["status"], errors[:3], report[-900:]))


def measure(base, case, route):
    root = base / (case + "-" + route)
    root.mkdir()
    files, queries = inputs(root, case)
    for name, args in commands(case, files, queries, route):
        gen = run(root, name + "-gen", ["lean", "--run", *args])
        require(gen)
        src = root / (name + ".lean")
        src.write_text(gen["stdout"])
        obj = src.with_suffix(".olean")
        cmd = ["lean", "-EhasSorry", "-j1", "-R", root, src]
        res = run(root, name, [*cmd, "-Dprofiler=true", "-Dprofiler.threshold=0", "-o", obj])
        report = (res.get("stdout") or "") + "\n" + (res.get("stderr") or "")
        if route == "emit" and lean_rejection(res):
            depth = "deep recursion" in report or "maximum recursion depth" in report
            timeout = "(deterministic) timeout" in report and "synthesize pending MVars" in report
            if (case == "one" and depth) or (case == "combined" and timeout):
                print(case, route, "depth" if depth else "heartbeats",
                      gen["wall_seconds"], res["wall_seconds"], res["max_rss_kib"] // 1024,
                      flush=True)
                return
        require(res)
        times = PREVIOUS["CHECK"].findall(report)
        if not times:
            raise ValueError("missing kernel profile")
        kernel = sum(float(n) * (1000 if unit == "s" else 1) for n, unit in times)
        stale = "-"
        if case == "one" and name == "Rows":
            old = files[0].read_bytes()
            files[0].write_bytes(old + b"\n")
            result = run(root, "stale", cmd)
            files[0].write_bytes(old)
            if (not lean_rejection(result)
                    or "string literal does not match" not in result["stdout"] + result["stderr"]):
                raise ValueError("missing stale input diagnostic")
            stale = f'{result["wall_seconds"]:.3f}'
        print(case, route, name, sum(f.stat().st_size for f in files),
              f'{gen["wall_seconds"]:.3f}', f'{res["wall_seconds"]:.3f}', f'{kernel:.1f}',
              max(gen["max_rss_kib"], res["max_rss_kib"]) // 1024,
              src.stat().st_size, obj.stat().st_size, stale, flush=True)


def main():
    cases = ["short", "edit", "parts", "combined", "four", "one", "three"]
    parser = argparse.ArgumentParser()
    parser.add_argument("--case", choices=cases)
    options = parser.parse_args()
    print("case route module input_bytes generate_s check_s kernel_ms peak_MiB source_bytes olean_bytes stale_s")
    with tempfile.TemporaryDirectory() as tmp:
        for case in ([options.case] if options.case else cases):
            for route in ("inline", "reuse", "emit"):
                measure(Path(tmp), case, route)


if __name__ == "__main__":
    main()
