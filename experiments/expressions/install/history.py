"""A trusted, fixed catalogue. No dynamic Lean text from user input."""
import ast
import json
from pathlib import Path
import sys
from installation import Install, lean, release, resolve, refresh, observations, whole
from explain import calls

STAGES = [
    ("first", ["base"], None, "base", None),
    ("prepend", ["extra","base"], None, "base", "order"),
    ("fill", ["extra","base"], "compact", "base", "extra.clock"),
    ("proof", ["extra","base"], "compact", "proof", None),
    ("failure", ["extra","base"], "compact", "broken", None),
    ("recover", ["extra","base"], "compact", "proof", None),
]
VALUES = [(0,0), (2,3), (4,6)]


def check(name, reply):
    compact = name not in ("first","prepend")
    chosen = "compact" if compact else "rich"
    assert reply["selected"].endswith("@play "+chosen)
    run = ast.literal_eval(reply["run"])
    assert run == ((VALUES, [1,0,0,1,0,1,0], 91) if compact else
                   (VALUES, [1,0,0,0,1,0,0,1,0], 105))
    assert reply["certified"] == (name != "failure")
    proof = reply["inspect"]
    if name == "failure":
        assert proof is None
        return
    assert f"InstalledPull.result uses InstalledPull.{chosen}\n" in proof
    assert f"InstalledPull.certified uses InstalledPull.{chosen}_correct" in proof
    assert "InstalledPull.publish uses _private.Review.0.InstalledPull.restore" in proof
    assert ("proof fun xs => Eq.trans" in proof) == (name in ("proof", "recover"))
    assert "List.reverse_reverse xs" in proof


def change_view(reply):
    # Both images and all proof modules stay byte-identical during this history.
    run = ast.literal_eval(reply["run"])
    n = len(run[0])
    for view, saved, cap in [("value",False,None), ("trace",True,None),
                             ("trace",True,91), ("value",False,None)]:
        detail, _ = calls(dict(proposal="share", inputs=[n,n], observe=view), "detail")
        assert detail["permitted"] == (view == "value")
        gate = observations(run, saved, cap)
        yield dict(length=n, require_checkpoint=saved, cap=cap, checkpoint=gate,
                   first_failure=gate if isinstance(gate, str) else
                   None if detail["permitted"] else detail["law"], share=detail)


def requests(out, reports):
    # Reconstruct a fresh Lean claim from each returned policy decision.
    # Keep the same compiled providers throughout. No imperative admission by label.
    lines = ["import Readers", "set_option warningAsError true",
             "namespace InstalledPull.Requests", "open Examples.ExecutionChoices Examples.JointChoices Receipts",
             "open OracleComputation OracleComputation.Plan",
             "open Examples.ObservationRequirements (count order reversed)"]
    for release, engine in [("first","rich"), ("fill","compact")]:
        for i, row in enumerate(reports[release]["views"]):
            need, cap = row["require_checkpoint"], row["cap"]
            lines.append(f"namespace View{engine}{i}")
            n = row["length"]
            lines.append(f"theorem supplied : sizeAt {engine} [6,0,1,7] = {n} := by")
            lines.append(f"  unfold sizeAt; rw [{engine}_correct]; rfl")
            if need:
                neg = "≠" if row["checkpoint"] == "first saved result differs" else "="
                lines.append(f"theorem state : rich.checkpoint {neg} {engine}.checkpoint := by " +
                             ("exact replace_checkpoint" if neg == "≠" else "rfl"))
            if cap is not None and row["checkpoint"] != "first saved result differs":
                op = ">" if isinstance(row["checkpoint"],str) else "≤"
                lines.append(f"theorem price : {engine}.instructions {op} {cap} := by " +
                             "rw [budget.1]; decide")
            lines.append(f"end View{engine}{i}")
    lengths = {row["length"] for r in reports.values() for row in r["views"]}
    n, = lengths
    for view in ("trace","value"):
        _, proof = calls(dict(proposal="share", inputs=[n,n], observe=view), "detail")
        lines += ["namespace " + view.capitalize(), *proof, "end " + view.capitalize()]
    lines.append("end InstalledPull.Requests")
    (out/"Requests.lean").write_text("\n".join(lines)+"\n")


def history(out):
    rows = resolve(out, [(order, entry) for _, order, entry, _, _ in STAGES])
    warm = Install(out/"warm")
    previous = None
    reports = {}
    for (name, _, _, edit, cell), oracle in zip(STAGES, rows, strict=True):
        trace, reads = refresh(previous, cell, oracle)
        assert trace == oracle
        previous = trace
        choice = trace.split()[0].split("/")[1].split("@")[0]
        reused, costs = release(warm, choice, edit)
        cold = Install(out/name)
        clean, totals = release(cold, choice, edit)
        assert reused == clean
        check(name, reused)
        unit = whole(cold.root, clean, choice)
        reports[name] = dict(unit=unit, trace=trace, reads=reads, answer=reused, warm=costs,
                             clean=totals, views=list(change_view(reused)) if edit != "broken" else [])
        print(name, reads, len(costs["built"]), costs["visited"], costs["read"],
              costs["files"], costs["receipts"], len(totals["built"]), totals["read"], unit, flush=True)
        (out/"history.json").write_text(json.dumps(reports, indent=2))
    requests(out, reports)
    return reports


def validate(reports):
    a, b, c, d, e, f = reports.values()
    assert [r["reads"] for r in reports.values()] == [4,5,4,0,0,0]
    assert "extra.clock" not in a["trace"] and "extra.clock=-" in b["trace"]
    assert a["answer"] == b["answer"]
    assert c["answer"]["selected"] != b["answer"]["selected"]
    assert c["answer"]["run"] == d["answer"]["run"] == e["answer"]["run"]
    assert c["answer"]["inspect"] != d["answer"]["inspect"]
    assert d["answer"] == f["answer"]
    proof = ["Review", "CheckPull", "InspectPull"]
    assert b["warm"]["built"] == []
    assert sum(len(v["warm"]["built"]) for v in reports.values()) == 17
    assert sum(len(v["clean"]["built"]) for v in reports.values()) == 40
    assert c["warm"]["built"] == ["SelectedPull", "CheckPull", "InspectPull"]
    assert d["warm"]["built"] == f["warm"]["built"] == proof
    assert e["warm"]["built"] == ["Review"] and not e["unit"]
    assert not c["warm"]["prior"] and d["warm"]["prior"] and not d["warm"]["afterProof"]
    assert all(len(row["views"]) == 4 for row in (a,b,c,d,f)) and not e["views"]
    for release in (a, c):
        loose, strict, bounded, again = release["views"]
        assert loose == again and loose["checkpoint"] == VALUES and loose["share"]["permitted"]
        assert strict["share"]["before"] == [(3,5), (3,5)]
        assert strict["share"]["after"] == [(3,5)] and not strict["share"]["permitted"]
        assert strict["first_failure"] == ("Runs.repeat_iff" if release is a
                                           else "first saved result differs")
        assert strict["checkpoint"] == (VALUES if release is a else "first saved result differs")
        assert bounded["checkpoint"] == ("first tick exceeds cap" if release is a
                                         else "first saved result differs")
    print("Matched six installations, clean builds, whole units and the four requests.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("enable assertions")
    validate(history(Path(sys.argv[1])))
