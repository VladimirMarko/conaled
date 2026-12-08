#!/usr/bin/env python3
"""Separate modeled-count and bounded-stack observations, never runtime rankings."""
import argparse
import json
import os
from pathlib import Path
import signal
import sys
import time

sys.path.insert(0, str(Path.cwd() / "experiments/realization-costs"))
import run as common
import secondary


def counts(art, output):
    output.mkdir()
    records = []
    for n in (0, 1, 16, 256, 4096):
        for shape in range(4):
            expensive, big = shape // 2, shape % 2
            cmd = [str(art/"run"), "counts", "counts", str(n), str(shape),
                   str(expensive), str(big), "1", "check", "1", "10"]
            text = common.run(output, f"counts-{n}-{shape}", cmd, timeout=120)
            out = json.loads(text)
            assert out["old"] == [2*max(n-1, 0), max(n-1, 0)], out
            assert out["cached"] == [n, max(n-1, 0)], out
            xs = common.rows(n, shape)
            record = max(xs, key=lambda r: common.key(r[0]-10, expensive, big)) if xs else None
            expected = list(map(str, record)) if record else None
            assert out["old_result"] == out["cached_result"] == expected, out
            records.append({"n": n, "shape": shape, "command": cmd, "output": out})
    common.save(output / "counts.json", records)
    print("PASS 20 modeled-count/output observations; not allocation or timing")


STACK_WRAPPER = """import json,os,resource,sys
limit=int(sys.argv[1])
resource.setrlimit(resource.RLIMIT_STACK,(limit,limit))
os.environ["LEAN_MAIN_USE_THREAD"]="0"
print(json.dumps({"effective_stack":resource.getrlimit(resource.RLIMIT_STACK),
 "LEAN_MAIN_USE_THREAD":os.environ["LEAN_MAIN_USE_THREAD"]}),file=sys.stderr,flush=True)
os.execv(sys.argv[2],sys.argv[2:])
"""


def stack(art, output, receipt, window, seconds):
    identity = secondary.verify(art, receipt)
    output.mkdir(exist_ok=True)
    config = {"identity": identity, "stack_bytes": [256*1024, 1024*1024, 8*1024*1024],
              "sizes": [16, 4096, 65536], "arms": ["select", "cached"], "repetitions": 3}
    config_path = output / "campaign.json"
    if config_path.exists():
        assert json.loads(config_path.read_text()) == config
    else:
        common.save(config_path, config)
    samples = output / "samples.jsonl"
    rows = {r["id"]: r for r in map(json.loads, samples.read_text().splitlines())} \
        if samples.exists() else {}
    index = len(list(output.glob("window-*.json")))
    context = {"authorization": window, "before": common.host(), "start": secondary.clocks()}
    end = time.monotonic() + seconds
    complete = False

    def save(row):
        with samples.open("a") as f:
            f.write(json.dumps(row)+"\n")
            f.flush()
            os.fsync(f.fileno())
        rows[row["id"]] = row

    try:
        for n in config["sizes"]:
            for limit in config["stack_bytes"]:
                for rep in range(3):
                    for arm in config["arms"][rep % 2:] + config["arms"][:rep % 2]:
                        key = f"{n}/{limit}/{arm}/{rep}"
                        if key in rows:
                            continue
                        failures = [r for r in rows.values() if r["id"].startswith(f"{n}/{limit}/{arm}/")
                                    and r.get("failure")]
                        if failures:
                            save({"id": key, "unavailable": "first-failure policy",
                                  "failure_record": failures[0]["id"]})
                            continue
                        if time.monotonic() + 122 > end:
                            raise secondary.WindowEnded()
                        block = dict(family="selection", n=n, shape=3, expensive=False,
                                     big=False, setup=1, apps=1, offset=10)
                        cmd = [sys.executable, "-c", STACK_WRAPPER, str(limit),
                               *secondary.command(art, block, arm, "check")]
                        row = {"id": key, "command": cmd, "window": index,
                               "start": secondary.clocks()}
                        try:
                            code, stdout, stderr, timeout = common.isolated_process(cmd)
                        except BaseException as error:
                            row.update(invalid=f"{type(error).__name__}: {error}",
                                       end=secondary.clocks())
                            save(row)
                            raise
                        row.update(exit=code, stdout=stdout, stderr=stderr, timeout=timeout,
                                   end=secondary.clocks())
                        gap = ((row["end"]["boottime"]-row["start"]["boottime"]) -
                               (row["end"]["monotonic"]-row["start"]["monotonic"]))
                        row["suspend_gap_seconds"] = gap
                        if gap > .1:
                            row["invalid"] = "host suspension"
                        if code:
                            row["failure"] = True
                        else:
                            effective = json.loads(stderr.splitlines()[0])
                            assert effective == {"effective_stack": [limit,limit],
                                                 "LEAN_MAIN_USE_THREAD": "0"}
                            out = json.loads(stdout)
                            common.validate((block["family"],arm,n,3,False,False,1),
                                            out, apps=1)
                            row["output"] = out
                        save(row)
                        if gap > .1:
                            raise secondary.WindowEnded()
        complete = True
    except secondary.WindowEnded:
        pass
    finally:
        context.update(end=secondary.clocks(), after=common.host(), complete=complete)
        common.save(output / f"window-{index}.json", context)
    print(json.dumps({"complete_stack_profile": complete, "records": len(rows)}))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("action", choices=("counts", "stack"))
    p.add_argument("artifacts", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("--receipt", type=Path)
    p.add_argument("--window")
    p.add_argument("--seconds", type=int, default=900)
    args = p.parse_args()
    if args.action == "counts":
        counts(args.artifacts.resolve(), args.output.resolve())
    else:
        if not args.window or not args.receipt or args.seconds < 123:
            p.error("stack needs root --window, --receipt, --seconds >= 123")
        def interrupted(_signum, _frame):
            raise KeyboardInterrupt("stack probe interrupted")
        signal.signal(signal.SIGTERM, interrupted)
        stack(args.artifacts.resolve(), args.output.resolve(), args.receipt,
              args.window, args.seconds)
