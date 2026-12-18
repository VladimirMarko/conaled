"""Replay one shared submission and control the observation at each boundary."""
import copy
import json
from pathlib import Path

from explain import inspect


def need(test):
    if not test:
        raise ValueError("unexpected diagnostic")


def emit(name, job):
    report, source = inspect(job, "detail", name)
    Path(name + ".lean").write_text(source)
    Path(name + ".out").write_text(json.dumps(report, sort_keys=True))
    print(name, len(source.encode()))
    return report


def replace(job, edits):
    fixed = copy.deepcopy(job)
    for path, key in edits.items():
        t = fixed["tree"]
        for i in path:
            t = t[int(i)]
        t[0] = key
    return fixed


def run():
    original = json.loads(Path("word.json").read_text())
    call = json.loads(Path("calls.json").read_text())
    puzzle = {"tree": ["roll", ["carry", ["roll", "a", "b"], "c"], ["roll", "a", "c"]],
              "claims": {"": "caabc", "11": "ab"}, "pins": {"1": "indirect"}}
    for mode in ["brief", "laws", "run", "detail"]:
        context = [json.dumps(inspect(x, mode, "Show")[0], separators=(",", ":")) + "\n"
                   for x in (puzzle, call)]
        Path("arm-" + mode).write_text("".join(context))
        if mode == "brief":
            old = context[1].replace('"producer":"checkpoint","reader":"project"', '"reader":"checkpoint"')
            Path("trial-brief").write_text(context[0] + old)
        print(mode, sum(len(s.encode()) for s in context))

    bare = emit("Bare", {"tree": original["tree"]})
    need(bare["meaning"] == "cba" and "first_dispute" not in bare)
    bad = emit("Wrong", original)
    need(bad["first_dispute"]["site"] == "1" and len(bad["disputes"]) == 2)
    change = replace(original, {"1": "carry"})
    exchange = copy.deepcopy(original)
    exchange["tree"][1] = ["roll", "b", "a"]
    for name, job in [("Change", change), ("Exchange", exchange)]:
        need(emit(name, job)["first_dispute"] is None)

    need(emit("Challenge", puzzle)["first_dispute"]["site"] == "11")
    fixed = replace(puzzle, {"1": "indirect", "11": "carry"})
    need(emit("Submission", fixed)["first_dispute"] is None)
    stale = emit("Stale", replace(puzzle, {"11": "carry"}))
    need(stale["meaning"] == "caabc" and stale["disputes"] ==
         [{"site": "1", "law": "Segment.carry_read", "required": "Explanation.indirect"}])
    share = emit("Share", call)
    need(not share["permitted"] and (share["producer"], share["reader"]) == ("checkpoint", "project"))
    need(emit("Repair", dict(call, proposal="swap"))["permitted"])
    need(emit("Copy", dict(call, observe="value"))["permitted"])
    distinct = {"inputs": [2, 3], "proposal": "swap"}
    need("permitted" not in emit("OpenView", distinct))
    need(emit("Counts", dict(distinct, observe="count"))["permitted"])
    need(not emit("Transcript", dict(distinct, observe="trace"))["permitted"])
    force = dict(proposal="force", inputs=[2], observe="value")
    need(emit("Defined", dict(force, model="twice"))["permitted"])
    need(not emit("Undefined", dict(force, model="empty"))["permitted"])
    for invalid in [dict(call, inputs=[2, 3]), dict(call, model="empty"), dict(original, pins={"2": "roll"})]:
        try:
            inspect(invalid, "brief", "Invalid")
        except ValueError:
            continue
        raise ValueError("invalid site or reuse accepted")


if __name__ == "__main__":
    run()
