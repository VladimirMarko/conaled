#!/usr/bin/env python3
"""Quiet-window compile phases using pinned, prechecked fixtures and native inputs."""
import argparse
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import time

sys.path.insert(0, str(Path.cwd() / "experiments/realization-costs"))
import run as common
import secondary


def objects(art):
    paths = list(json.loads((art / "native-inputs.json").read_text()))
    return [str(art / f"{i}.o") for i,p in enumerate(paths)
            if Path(p).resolve() != art / "Main.c"]


def prepare_native(art, fixtures):
    results = []
    for row in json.loads((fixtures / "fixtures.json").read_text()):
        source = Path(row["source"])
        target = source.parent
        common.run(target, "cc", ["leanc", "-O2", "-c", str(source.with_suffix(".c")),
                                  "-o", str(target / "Probe.o")])
        common.run(target, "link", ["leanc", "-O2", "-o", str(target/"run"),
                                    *objects(art), str(target/"Probe.o")])
        text = common.run(target, "native-check", [str(target/"run"), *row["args"]])
        assert json.loads(text) == row["expected"], row
        results.append(dict(fixture=target.name, status="ok", output=json.loads(text),
            artifacts={p.name: {"sha256": common.sha(p), "bytes": p.stat().st_size}
                       for p in (source,source.with_suffix(".c"),target/"Probe.o",target/"run")}))
        common.save(fixtures / "native-checks.json", results)
    print("PASS all compile-fixture native outputs; no timing data")


def measure(art, fixtures, output, receipt, window, seconds):
    identity = secondary.verify(art, receipt)
    rows = json.loads((fixtures / "fixtures.json").read_text())
    for row in rows:
        assert common.sha(Path(row["source"])) == row["sha256"]
    native = json.loads((fixtures / "native-checks.json").read_text())
    assert len(native) == len(rows) and all(r["status"] == "ok" for r in native)
    for row in native:
        for name, data in row["artifacts"].items():
            assert common.sha(fixtures / row["fixture"] / name) == data["sha256"]
    env = common.lean_env(art)
    # Explicit /usr/bin/env keeps the timed process's exact import path in its command.
    prefix = ["/usr/bin/env", f"LEAN_PATH={env['LEAN_PATH']}"]
    output.mkdir(exist_ok=True)
    config = {"identity": identity, "fixtures": rows,
              "fixture_manifest_sha256": common.sha(fixtures/"fixtures.json"),
              "native_checks_sha256": common.sha(fixtures/"native-checks.json"),
              "phases": ["lean-no-c", "lean-emit-c", "native-compile", "native-link"],
              "warmups": 2, "repetitions": 9, "timeout": 120}
    if (output/"campaign.json").exists():
        assert json.loads((output/"campaign.json").read_text()) == config
    else:
        common.save(output/"campaign.json", config)
    samples = output / "samples.jsonl"
    existing = {r["id"]:r for r in map(json.loads, samples.read_text().splitlines())} \
        if samples.exists() else {}
    groups = {}
    for row in rows:
        groups.setdefault(row["group"], []).append(row)
    window_id = len(list(output.glob("window-*.json")))
    context = {"authorization": window, "start": secondary.clocks(), "before": common.host()}
    deadline = time.monotonic() + seconds
    complete = False

    def save(row):
        with samples.open("a") as f:
            f.write(json.dumps(row)+"\n")
            f.flush()
            os.fsync(f.fileno())
        existing[row["id"]] = row

    try:
        for group, arms in groups.items():
            for phase in config["phases"]:
                for rep in range(-2,9):
                    rotation = (rep+2) % len(arms)
                    for fixture in arms[rotation:]+arms[:rotation]:
                        stem = f"{group}/{phase}/{fixture['arm']}/"
                        key = stem + str(rep)
                        if key in existing:
                            continue
                        failures = [r for k,r in existing.items() if k.startswith(stem)
                                    and r.get("terminal_failure")]
                        if failures:
                            save(dict(id=key, unavailable="first-failure policy",
                                      failure_record=failures[0]["id"]))
                            continue
                        if time.monotonic()+122 > deadline:
                            raise secondary.WindowEnded()
                        source = Path(fixture["source"])
                        dest = output / source.parent.name
                        dest.mkdir(exist_ok=True)
                        # Native phases use immutable prechecked C/objects, not a failed
                        # or interrupted earlier phase's incidental output.
                        cmds = {
                            "lean-no-c": prefix+["lean","-EhasSorry",f"--root={source.parent}",str(source)],
                            "lean-emit-c": prefix+["lean","-EhasSorry",f"--root={source.parent}",
                                "-o",str(dest/"Probe.olean"),"-c",str(dest/"Probe.c"),str(source)],
                            "native-compile": ["leanc","-O2","-c",str(source.with_suffix(".c")),
                                               "-o",str(dest/"Probe.o")],
                            "native-link": ["leanc","-O2","-o",str(dest/"run"),
                                            *objects(art),str(source.parent/"Probe.o")],
                        }
                        rss = dest / f"{phase}-{rep}.rss"
                        cmd = ["/usr/bin/time","-f","%M","-o",str(rss),*cmds[phase]]
                        sample = dict(id=key, group=group, arm=fixture["arm"], phase=phase,
                                      repetition=rep, window=window_id, command=cmd,
                                      start=secondary.clocks())
                        try:
                            code,stdout,stderr,timeout = common.isolated_process(cmd)
                            sample["end"] = secondary.clocks()
                            sample.update(exit=code,stdout=stdout,stderr=stderr,timeout=timeout)
                            if code:
                                sample.update(invalid="process failure",terminal_failure=True)
                            if rss.exists():
                                sample["rss_raw"] = rss.read_text()
                                if sample["rss_raw"].strip().isdigit():
                                    sample["peak_rss_kib"] = int(sample["rss_raw"])
                            products = {"lean-no-c":[],
                                "lean-emit-c":["Probe.olean","Probe.c"],
                                "native-compile":["Probe.o"],"native-link":["run"]}[phase]
                            if code == 0:
                                sample["products"] = {name:{"sha256":common.sha(dest/name),
                                    "bytes":(dest/name).stat().st_size} for name in products}
                        except BaseException as error:
                            sample["invalid"] = f"{type(error).__name__}: {error}"
                            raise
                        finally:
                            if "end" not in sample:
                                sample["end"] = secondary.clocks()
                            sample["process_wall_seconds"] = sample["end"]["monotonic"]-sample["start"]["monotonic"]
                            gap = sample["end"]["boottime"]-sample["start"]["boottime"]-sample["process_wall_seconds"]
                            sample["suspend_gap_seconds"] = gap
                            if gap > .1:
                                sample["invalid"] = "host suspension"
                            save(sample)
                        if gap > .1:
                            raise secondary.WindowEnded()
        complete = True
    except secondary.WindowEnded:
        pass
    finally:
        context.update(end=secondary.clocks(),after=common.host(),complete=complete)
        common.save(output/f"window-{window_id}.json",context)
    print(json.dumps({"complete_compile_profile":complete,"records":len(existing)}))


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("action",choices=("prepare","measure"))
    p.add_argument("artifacts",type=Path)
    p.add_argument("fixtures",type=Path)
    p.add_argument("--output",type=Path)
    p.add_argument("--receipt",type=Path)
    p.add_argument("--window")
    p.add_argument("--seconds",type=int,default=900)
    args=p.parse_args()
    if args.action=="prepare":
        prepare_native(args.artifacts.resolve(),args.fixtures.resolve())
    else:
        if not args.output or not args.receipt or not args.window or args.seconds<123:
            p.error("measure requires --output, --receipt, --window, --seconds >=123")
        def interrupted(_signum,_frame):
            raise KeyboardInterrupt("compile measurement interrupted")
        signal.signal(signal.SIGTERM,interrupted)
        measure(args.artifacts.resolve(),args.fixtures.resolve(),args.output.resolve(),
                args.receipt,args.window,args.seconds)
