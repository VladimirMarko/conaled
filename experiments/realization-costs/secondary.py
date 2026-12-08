#!/usr/bin/env python3
"""Resumable blocked #795 runner. Requires an explicit root quiet-window grant."""
import argparse
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import random
import shutil
import signal
import statistics
import subprocess
import time

import design
import run as common


def clocks():
    return {"utc": datetime.now(timezone.utc).isoformat(), "wall": time.time(),
            "monotonic": time.monotonic(),
            "boottime": time.clock_gettime(time.CLOCK_BOOTTIME)}


def command(art, block, arm, mode):
    cmd = common.command(art, design.cell(block, arm), mode)
    cmd[-2:] = [str(block["apps"]), str(block["offset"])]
    return cmd


def verify(art, receipt):
    sources = json.loads((art / "source-inputs.json").read_text())
    current = common.identities()
    binding = None
    if sources != current:
        binding = json.loads((art / "harness-binding.json").read_text())
        if binding["original"] != sources or binding["current"] != current:
            raise RuntimeError("source identity changed; prepare or explicitly bind harness changes")
    artifacts = json.loads((art / "artifacts.json").read_text())
    for name, data in artifacts.items():
        if common.sha(art / name) != data["sha256"]:
            raise RuntimeError(f"artifact changed: {name}")
    candidate = json.loads(receipt.read_text())
    if candidate["status"] != "ok":
        raise RuntimeError("unsuccessful candidate receipt")
    for path, digest in current.items():
        data = subprocess.check_output(
            ["git", "show", f"{candidate['candidate']}:{path}"], cwd=common.ROOT)
        if common.hashlib.sha256(data).hexdigest() != digest:
            raise RuntimeError(f"candidate differs: {path}")
    return {"candidate": candidate["candidate"], "receipt_sha256": common.sha(receipt),
            "source_inputs_sha256": common.sha(art / "source-inputs.json"),
            "artifacts_sha256": common.sha(art / "artifacts.json"),
            "harness_binding_sha256": common.sha(art / "harness-binding.json") if binding else None,
            "protocol_sha256": common.sha(common.HERE / "Protocol-v2.md"),
            "design_sha256": common.sha(common.HERE / "design.py")}


def selected(section, allocation=False):
    bs = [b for b in design.blocks() if section == "all" or b["section"] == section]
    if allocation:
        bs = [b for b in bs if b["section"] in ("representations", "reuse") or
              (b["family"] == "selection" and b["n"] in (0, 1, 256))]
    return bs


def next_counts(block, pilot):
    """All-arm rule, never choose a batch from the apparent winner."""
    if any(r.get("unavailable") or r.get("invalid") for r in pilot):
        return block
    family = block["family"]
    phases = ({"apps": ("apply_ns",)} if family in ("selection", "components")
              else {"apps": ("setup_ns", "apply_ns")} if family == "reuse"
              else {"setup": ("setup_ns",), "apps": ("apply_ns",)})
    updated = dict(block)
    for field, metrics in phases.items():
        medians = [statistics.median(r["output"][metric] for r in pilot if r["arm"] == arm)
                   for metric in metrics for arm in block["arms"]]
        if min(medians) < 10_000_000 and max(medians) < 100_000_000:
            updated[field] = min(block[field] * 10, 1_000_000)
    return updated


class WindowEnded(Exception):
    pass


class Campaign:
    def __init__(self, art, output, identity, section, mode, window, seconds):
        self.art, self.output, self.mode = art, output, mode
        output.mkdir(exist_ok=True)
        self.samples = output / "samples.jsonl"
        config = {"identity": identity, "section": section, "mode": mode,
                  "blocks": selected(section, mode == "allocation")}
        config_path = output / "campaign.json"
        if config_path.exists():
            if json.loads(config_path.read_text()) != config:
                raise RuntimeError("campaign identity/configuration changed")
        else:
            if self.samples.exists():
                raise RuntimeError("samples without campaign receipt")
            common.save(config_path, config)
        self.blocks = config["blocks"]
        self.rows = {}
        if self.samples.exists():
            for line in self.samples.read_text().splitlines():
                row = json.loads(line)  # fail closed on a torn final record
                if row["id"] in self.rows:
                    raise RuntimeError("duplicate sample identity")
                self.rows[row["id"]] = row
        self.failed = {}
        for row in self.rows.values():
            if row.get("terminal_failure"):
                self.failed[(row["block"]["id"], row["arm"])] = row["id"]
        self.window = len(list(output.glob("window-*.json")))
        self.start = clocks()
        self.deadline = self.start["monotonic"] + seconds
        self.window_receipt = {"authorization": window, "seconds": seconds,
                               "start": self.start, "before": common.host()}
        common.save(output / f"window-{self.window}.json", self.window_receipt)

    def append(self, row):
        with self.samples.open("a") as f:
            f.write(json.dumps(row) + "\n")
            f.flush()
            os.fsync(f.fileno())
        self.rows[row["id"]] = row

    def sample(self, block, arm, stage, level, rep):
        key = f"{block['id']}/{stage}/{level}/{rep}/{arm}"
        if key in self.rows:
            row = self.rows[key]
            if row["block"] != block:
                raise RuntimeError("resumed batch differs")
            return row
        row = {"id": key, "block": block, "arm": arm, "stage": stage,
               "level": level, "repetition": rep, "window": self.window}
        failure = self.failed.get((block["id"], arm))
        if failure:
            row.update(unavailable="first-failure policy", failure_record=failure)
            self.append(row)
            return row
        if time.monotonic() + 122 > self.deadline:
            raise WindowEnded()
        rss = self.output / (key.replace("/", "-") + ".rss")
        cmd = [shutil.which("time") or "/usr/bin/time", "-f", "%M", "-o", str(rss),
               *command(self.art, block, arm, self.mode)]
        row.update(command=cmd, start=clocks())
        try:
            code, stdout, stderr, timeout = common.isolated_process(cmd)
            row.update(exit=code, stdout=stdout, stderr=stderr, timeout=timeout)
            if rss.exists():
                row["rss_raw"] = rss.read_text()
                if row["rss_raw"].strip().isdigit():
                    row["peak_rss_kib"] = int(row["rss_raw"])
            if code != 0:
                row.update(invalid="process failure", terminal_failure=True)
                self.failed[(block["id"], arm)] = key
            else:
                out = json.loads(stdout)
                common.validate(design.cell(block, arm), out, full=False,
                                apps=block["apps"], offset=block["offset"])
                row["output"] = out
        except BaseException as error:
            row["invalid"] = f"{type(error).__name__}: {error}"
            # A correctness error requires a repaired/rebound campaign.
            if not isinstance(error, (KeyboardInterrupt, SystemExit)):
                common.save(self.output / "STOP.json", row)
            raise
        finally:
            row["end"] = clocks()
            gap = ((row["end"]["boottime"] - row["start"]["boottime"]) -
                   (row["end"]["monotonic"] - row["start"]["monotonic"]))
            row["suspend_gap_seconds"] = gap
            if gap > .1:
                row["invalid"] = "host suspension"
            self.append(row)
        if row["suspend_gap_seconds"] > .1:
            raise WindowEnded()
        return row

    def execute(self):
        if (self.output / "STOP.json").exists():
            raise RuntimeError("campaign stopped for correctness/harness repair")
        complete = False
        try:
            for initial in self.blocks:
                block = dict(initial)
                if self.mode == "measure":
                    level = 0
                    while True:
                        pilots = []
                        for rep in range(3):
                            arms = block["arms"][rep % len(block["arms"]):] + \
                                   block["arms"][:rep % len(block["arms"])]
                            for arm in arms:
                                pilots.append(self.sample(block, arm, "pilot", level, rep))
                        updated = next_counts(block, pilots)
                        if updated == block:
                            break
                        block, level = updated, level + 1
                else:
                    level = 0
                reps = range(-2, 9) if self.mode == "measure" else range(3)
                for rep in reps:
                    rotation = (rep + 2) % len(block["arms"])
                    for arm in block["arms"][rotation:] + block["arms"][:rotation]:
                        self.sample(block, arm, "recorded", level, rep)
            complete = True
        except WindowEnded:
            pass
        finally:
            self.window_receipt.update(end=clocks(), after=common.host(), complete=complete)
            common.save(self.output / f"window-{self.window}.json", self.window_receipt)
            summarize(self.output)
        print(json.dumps({"complete_profile": complete, "samples": len(self.rows),
                          "output": str(self.output)}), flush=True)


def summarize(output):
    path = output / "samples.jsonl"
    rows = [json.loads(line) for line in path.read_text().splitlines()] if path.exists() else []
    config = json.loads((output / "campaign.json").read_text())
    summaries, ratios = [], []
    rng = random.Random(795)
    required = 9 if config["mode"] == "measure" else 3
    for initial in config["blocks"]:
        block_rows = [r for r in rows if r["block"]["id"] == initial["id"] and
                      r["stage"] == "recorded" and r["repetition"] >= 0]
        valid = [r for r in block_rows if "output" in r and
                 not r.get("invalid") and not r.get("unavailable")]
        metrics = sorted({key for r in valid for key in r["output"]
                          if key.endswith(("_ns", "_small_allocations"))})
        by_metric = {}
        for arm in initial["arms"]:
            for metric in metrics:
                observed = {r["repetition"]: r["output"][metric]
                            for r in valid if r["arm"] == arm and metric in r["output"]}
                if not observed:
                    continue
                values = list(observed.values())
                median = statistics.median(values)
                summary = {"block": initial["id"], "arm": arm, "metric": metric,
                           "values": observed, "median": median, "min": min(values),
                           "max": max(values),
                           "mad": statistics.median(abs(v-median) for v in values),
                           "complete_repetitions": len(values) == required}
                if metric.endswith("_ns"):
                    summary["resolution_limited"] = median < 10_000_000
                summaries.append(summary)
                by_metric.setdefault(metric, {})[arm] = summary
        # Components are separate operations, not competing algorithms.
        if initial["family"] == "components" or config["mode"] != "measure":
            continue
        baseline = initial["arms"][0]
        for metric, arms in by_metric.items():
            if baseline not in arms:
                continue
            base = arms[baseline]
            for arm, other in arms.items():
                if arm == baseline:
                    continue
                paired = [v/base["values"][rep] for rep, v in other["values"].items()
                          if rep in base["values"] and base["values"][rep] > 0]
                if not paired:
                    continue
                boots = sorted(statistics.median(rng.choices(paired, k=len(paired)))
                               for _ in range(10000))
                ratios.append({"block": initial["id"], "metric": metric, "arm": arm,
                    "baseline": baseline, "ratios": paired, "median": statistics.median(paired),
                    "descriptive_95_percent": [boots[249], boots[9749]],
                    "eligible_for_gate": len(paired) == 9 and
                        not base["resolution_limited"] and not other["resolution_limited"] and
                        metric != "first_ns" and
                        not any(r.get("terminal_failure") for r in rows
                                if r["block"]["id"] == initial["id"] and r["arm"] in (arm, baseline))})
    common.save(output / "summary.json", summaries)
    common.save(output / "ratios.json", ratios)
    common.save(output / "missing.json", [r for r in rows if r.get("invalid") or r.get("unavailable")])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("action", choices=("run", "summarize"))
    p.add_argument("artifacts", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("--section", choices=("all", "representations", "selection-small",
                   "selection-large", "reuse", "components"), default="representations")
    p.add_argument("--mode", choices=("measure", "allocation"), default="measure")
    p.add_argument("--receipt", type=Path)
    p.add_argument("--window")
    p.add_argument("--seconds", type=int, default=900)
    args = p.parse_args()
    if args.action == "summarize":
        summarize(args.output)
        return
    if not args.window or not args.receipt or args.seconds < 123:
        p.error("run requires root --window, successful --receipt and --seconds >= 123")
    identity = verify(args.artifacts.resolve(), args.receipt)
    def interrupted(_signum, _frame):
        raise KeyboardInterrupt("measurement interrupted")
    signal.signal(signal.SIGTERM, interrupted)
    Campaign(args.artifacts.resolve(), args.output.resolve(), identity,
             args.section, args.mode, args.window, args.seconds).execute()


if __name__ == "__main__":
    main()
