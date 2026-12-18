"""Produce an inspection view and optional Lean replay for a small closed grammar."""
import argparse
import json
from pathlib import Path

LAWS = {"roll": "Segment.roll_read", "carry": "Segment.carry_read",
        "indirect": "Explanation.indirect"}
RULES = {"roll": "roll(s,u,v) reads v++u", "carry": "carry(s,u,v) reads u++v",
         "indirect": "carry(s,u,v) reads u++v via roll(s,v,u)"}
INPUTS = {"a": "00", "b": "01", "c": "10"}


def bits(s):
    return "[" + ",".join("true" if x == "1" else "false" for x in s) + "]"


def sample(s):
    return "".join(INPUTS[k] for k in s)


def expression(s):
    return "(" + " ++ ".join(s) + ")"


def words(job, view):
    nodes, proof, disputes = {}, [], []
    claims, pins = job.get("claims", {}), job.get("pins", {})
    if not isinstance(claims, dict) or not isinstance(pins, dict):
        raise ValueError("expected path maps")

    def visit(tree, path):
        if isinstance(tree, str) and tree in INPUTS:
            return tree, "." + tree
        if not isinstance(tree, list) or len(tree) != 3 or tree[0] not in LAWS:
            raise ValueError("expected a,b,c or a labelled binary gate")
        key, l, r = tree
        x, lhs = visit(l, path+"1")
        y, rhs = visit(r, path+"2")
        result = y+x if key == "roll" else x+y
        term = f"(.join .{key} {lhs} {rhs})"
        name = "step" + path
        nodes[path] = dict(provider="roll" if key == "roll" else "carry",
                           arguments=["s", x, y], law=LAWS[key], result=result)
        proof.extend([f"def {name} : Tree := {term}",
                      f"theorem {name}_word (a b c : Word) : {name}.expr.word a b c = {expression(result)} := by",
                      f"  simp [{name},Tree.expr,Expr.word,Expr.fold]",
                      f"#check law {name}"])
        if path in claims:
            want = claims[path]
            if not isinstance(want, str) or not want or set(want) - INPUTS.keys():
                raise ValueError("expected nonempty word over abc")
            if want != result:
                proof.extend([f"theorem {name}_diff : Tree.raw {bits(sample(want))} " +
                              " ".join(f"(Segment.read {bits(sample(want))} {bits(v)})" for v in INPUTS.values()) +
                              f" {name} ≠ Segment.read {bits(sample(want))} {bits(sample(want))} :=",
                              f"  separates {name} {' '.join(map(bits,INPUTS.values()))} _ (by decide)"])
                disputes.append(dict(site=path, law=LAWS[key], actual=result, expected=want,
                                     input=INPUTS, window=sample(want)))
        return result, term

    result, _ = visit(job["tree"], "")
    if not nodes or (claims.keys() | pins.keys()) - nodes.keys():
        raise ValueError("gate site required")
    for path in nodes:
        if path:
            ds = ",".join("true" if k == "2" else "false" for k in path)
            proof.append(f"theorem site{path} : step.site [{ds}] = some step{path} := rfl")
    for path, pin in pins.items():
        if pin not in LAWS:
            raise ValueError("unknown proof label")
        mismatch = nodes[path]["law"] != LAWS[pin]
        if mismatch:
            disputes.append(dict(site=path, law=nodes[path]["law"], required=LAWS[pin]))
        ds = ",".join("true" if k == "2" else "false" for k in path)
        op = "≠" if mismatch else "="
        proof.append(f"theorem pin{path} : step.witness [{ds}] {op} some .{pin} := by decide")
    proof.extend(["#check faithful step", "#print axioms Explanation.law",
                  "#print axioms Explanation.faithful"])
    report = dict(meaning=result, dependencies=sorted({v["law"] for v in nodes.values()}))
    if claims or pins:
        report["first_dispute"] = next(iter(disputes), None)
    if view == "detail":
        report.update(nodes=nodes, disputes=disputes, claims=claims, pins=pins,
                      scope="all binary words and windows, named equation labels")
    if view == "laws":
        report = {LAWS[k]: v for k, v in RULES.items()}
    if view == "run":
        def execute(t, data):
            if isinstance(t, str):
                return data[t]
            k, l, r = t
            u, v = execute(l, data), execute(r, data)
            return v+u if k == "roll" else u+v
        report = [dict(inputs=x, result=execute(job["tree"], x))
                  for x in [INPUTS, dict(a="0", b="0", c="1")]]
    return report, proof


def force(job, view):
    n, = job["inputs"]
    model = job["model"]
    if type(n) is not int or n < 0 or model not in ("empty", "twice") or job.get("observe") != "value":
        raise ValueError("force needs one input, known model and value observer")
    available = model == "twice"
    if available:
        proof = [f"theorem permission : Refines twice (fun _ v => v) (demand {n}) (eager {n}) :=",
                 f"  (Examples.ObservationRequirements.pure (o := twice) (n := {n}) (a := {n}+2) (Part.mem_some _)).2"]
    else:
        proof = [f"theorem permission : ¬Refines (fun _ => Part.none) (fun _ v => v) (demand {n}) (eager {n}) :=",
                 f"  missing {n}"]
    proof.append("#print axioms permission")
    report = dict(model=model, input=n, proposal="force", permitted=available,
                  condition="query returns at this input", law="Plan.force_iff")
    if view == "run":
        report = dict(original=n+1, eager=n+1 if available else None)
    if view == "laws":
        report = {"Plan.force_iff":"forcing a discarded read before delivery requires its termination"}
    return report, proof


def calls(job, view):
    if job["proposal"] == "force":
        return force(job, view)
    if job.get("model", "twice") != "twice":
        raise ValueError("size receipts require the twice model")
    n, m = job["inputs"]
    if any(type(i) is not int or i < 0 for i in [n, m]):
        raise ValueError("natural inputs required")
    change, observer = job["proposal"], job.get("observe")
    if change not in ("share", "swap") or change == "share" and n != m:
        raise ValueError("share only applies to identical inputs")
    views = {"value": "(fun _ v => v)", "count": "count", "trace": "(fun t _ => t)"}
    sharing = change == "share"
    before = [(n,n+2), (m,m+2)]
    after = before[:1] if sharing else before[::-1]
    value = n + m + 4
    proof = [f"#check only_saved saved {i} (by decide)" for i in (n, m)]
    proof += ["#check expansion", "#check exposed " + str(n),
              f"#check sharing {n}" if sharing else f"#check reordering {n} {m}",
              "#print axioms Receipts.only_saved", "#print axioms Receipts.reordering",
              "#print axioms Receipts.sharing"]
    report = dict(value=value, calls=[len(before),len(after)], producer="checkpoint", reader="project",
                  row="saved", cost_per_original=[5,1], model="twice", proposal=change,
                  law="Runs.repeat_iff" if sharing else "Runs.swap_iff")
    proof.append(f"theorem chosen : saved.val = (.{report['producer']}, .{report['reader']}) := rfl")
    source = f"(order {n} {m})"
    target = f"(valueTwice {n})" if sharing else f"(reversed {n} {m})"
    for side, plan, log in [("before",source,before), ("after",target,after)]:
        proof.append(f"theorem {side} : Runs twice {plan} {log} {value} := " +
                     (f"(sharing {n}).1" if len(log) == 1 else
                      f"(ordered_calls {n} {m})." + ("1" if side == "before" else "2")))
    if observer is not None:
        ok = {"value": True, "count": len(before) == len(after), "trace": before == after}[observer]
        report.update(observer=observer, permitted=ok)
        proof.append(f"theorem permission : {'' if ok else '¬ '}Refines twice {views[observer]} {source} {target} := by")
        direction = "mpr" if ok else "not.mpr"
        proof.append(f"  exact (before.compare after {views[observer]}).{direction} (by decide)")
    if view == "detail":
        report.update(before=before, after=after, evidence=["JointChoices.linked",
                      "Receipts.only_saved", "Receipts.expansion", "Receipts.exposed"],
                      needs="fixed plus-two oracle, projected answer, write-only log, specified view",
                      selection="only saved keeps (n+2,n+1) among raw, local and checkpoint rows",
                      limits=dict(tokens=5, calls=1, pin="project"),
                      change="partial oracle requires new progress evidence",
                      remaining=[] if observer else ["observer"])
    if view == "laws":
        report = {"Runs.repeat_iff":"log twice vs once must agree under view",
                  "Runs.swap_iff":"both log orders must agree under view",
                  "only_saved":"5 tokens and 1 call, checkpoint required, only saved fits the three rows"}
    if view == "run":
        def execute(indices, copy):
            log = []
            for i in indices:
                log.append((i, i+2))
            values = [v for _, v in log]
            return log, sum(values * (2 if copy else 1))
        left, original = execute([n, m], False)
        right, modified = execute([n] if sharing else [m, n], sharing)
        if original != modified:
            raise ValueError("unexpected value change")
        report = dict(before=left, after=right, result=modified)
    return report, proof


def inspect(job, view, name):
    report, proof = words(job, view) if "tree" in job else calls(job, view)
    src = ["import Meaning", "import Receipts", "set_option warningAsError true",
           "open Explanation Segment Receipts OracleComputation OracleComputation.Plan",
           "open Examples.ExecutionChoices Examples.JointChoices",
           "open Examples.ObservationRequirements (count order reversed)", "namespace Proof" + name, *proof, "end Proof" + name]
    return report, "\n".join(src) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("file", type=Path)
    parser.add_argument("--view", choices=["brief", "detail", "laws", "run"], default="brief")
    parser.add_argument("--emit", type=Path)
    args = parser.parse_args()
    name = args.emit.stem if args.emit else "Evidence"
    if not name.isascii() or not name.isalpha():
        parser.error("use an alphabetic Lean module name")
    report, source = inspect(json.loads(args.file.read_text()), args.view, name)
    if args.emit:
        args.emit.write_text(source)
    print(json.dumps(report, separators=(",", ":")))
