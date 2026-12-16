"""Locate selected names in two frozen, already checked project bodies."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys

root = Path(__file__).resolve().parents[3]
examples = root / "experiments" / "expressions"
catalogs = examples / "groups"
sys.path[:0] = [str(root / "scripts"), str(catalogs)]
from forms import forms
from groups import expand


def pinned(project, body):
    expected = {
        "Cross": "e71fa6b186d76cc7019790de4f724430ed08a277f3872a608f39f4c7882a608b",
        "TapeExample": "a5848c93fd695ddd7159f15018c6a377bc1a8cbb46fa848dc0b8882ecf7f5a01",
    }
    if sha256(body).hexdigest() != expected[project]:
        raise ValueError(f"unexpected {project} body")


def word(s):
    if not re.fullmatch(r"[a-zA-Z][a-zA-Z0-9_.]*", s):
        raise ValueError("unexpected identifier")
    return json.dumps(s)


def lean_list(items):
    return "[" + ", ".join(items) + "]"


def support(row):
    return {field.split("=", 1)[0] for field in row[1:]}


def projections(row):
    label = row[0]
    if "/" in label:
        answer, origin = label.split("/", 1)[1].split("@")
        provider = [label.split("/", 1)[0], origin]
    else:
        answer, provider = label, None
    return dict(answer=answer, provider=provider, support=support(row), trace=row[1:])


def changes(previous, current, cell):
    result = {name: [] for name in ("answer", "provider", "support", "trace", "recheck")}
    for i, (old, new) in enumerate(zip(previous, current, strict=True)):
        if cell in support(old):
            result["recheck"].append(i)
        elif old != new:
            raise ValueError(f"changed use {i} outside affected region")
        before, after = projections(old), projections(new)
        for name in before:
            if before[name] != after[name]:
                result[name].append(i)
    return result


def prices(state, uses, words):
    rows = state["rows"]
    n = len(rows)
    visited, leaves, joins = state["work"]
    setup = "edit" not in state
    if setup:
        affected = range(n)
        joins = n - 1
    else:
        affected = state["changes"]["recheck"]
        if visited != 1 + 2 * joins or leaves != len(affected):
            raise ValueError("unexpected work")
    traces = [len(row)-1 for row in rows]
    distinct = {name: size for (_, _, name), size in zip(uses, traces, strict=True)}
    touched = {uses[i][2] for i in affected}
    shared_updates = sum(1 + words + 3*distinct[name] for name in touched)
    writes = (1 + words)*len(affected) + 3*sum(traces[i] for i in affected)
    return dict(fresh=n + 2*sum(traces),
                shared=n + len(distinct) + 2*sum(distinct.values()),
                shared_flat=n + shared_updates + (0 if setup else 2*len(distinct)),
                flat=writes + (0 if setup else 2*n),
                tree=writes + 2*visited + (1+words)*joins)


def history(tables, selected, uses):
    def order(groups):
        return (".order", ".order " + lean_list(map(word, groups)))
    other = "Tape" if selected == "Counter" else "Counter"
    base = [order([selected, other])]
    for group, text in tables.items():
        for number, (_, (_, module, decl, name)) in enumerate(
                forms(text, word=r"[a-zA-Z][a-zA-Z0-9_]*"), 1):
            key = f".entry (.provider {word(group)}) {word(name)}"
            item = f".direct {word('.'.join(module))} {word('.'.join(decl))} {number}"
            base.append((key, item))
    def entry(group, name):
        place = ".localName" if group == "local" else f"(.provider {word(group)})"
        return f".entry {place} {word(name)}"

    swap = order([other, selected])
    yes = entry("local", "yes")
    zero = entry("local", "zero")
    edits = [swap, base[0], (yes, '.alias "zero"'), swap,
             (entry("Tape", "zero"), '.direct "Init" "Nat.succ" 25'),
             (entry("Counter", "zero"), ".absent"),
             (zero, '.alias "yes"'), (zero, '.alias "flag"'),
             (entry("local", "flag"), '.direct "Init" "Nat.zero" 2'),
             (zero, ".absent"), (yes, ".absent"), swap,
             (entry("Tape", "start"), '.direct "Steps" "SingleDraw.start" 10')]
    roster = sorted({row[2] for row in uses} | {"flag", "zero", "yes", "start"})
    slots = [".order"] + [entry(g, s) for g in ["local", selected, other] for s in roster]
    names = lean_list(word(row[2]) for row in uses)

    def send(pairs):
        return lean_list(f"({k}, {v})" for k, v in pairs)
    query = (f"import Examples.LexicalWork\n#eval Examples.Lexical.display "
             f"{lean_list(slots)} {names} {send(base)} {send(edits)}\n")
    response = subprocess.run(["lean", "--stdin"], input=query, text=True,
                              stdout=subprocess.PIPE, check=True)
    states = []
    for line in response.stdout.splitlines():
        fields = line.split()
        if fields[0] == "#":
            states.append(dict(work=list(map(int, fields[1:])), rows=[]))
        else:
            states[-1]["rows"].append(fields)
    if len(states) != len(edits)+1 or any(len(s["rows"]) != len(uses) for s in states):
        raise ValueError("incomplete report")
    labels = ["order"] + [f"{g}.{s}" for g in ["local", selected, other] for s in roster]
    cells = dict(zip(slots, labels, strict=True))
    for old, new, (key, value) in zip(states[:-1], states[1:], edits, strict=True):
        new["edit"] = [cells[key], value]
        new["changes"] = changes(old["rows"], new["rows"], cells[key])
        if len(new["changes"]["recheck"]) != new["work"][1]:
            raise ValueError("flat and tree regions disagree")
    retained = {}
    for state in states:
        cell = state["edit"][0] if retained else None
        dirty = {name for name, row in retained.items() if cell in support(row)}
        fresh = {name: row for (_, _, name), row in zip(uses, state["rows"], strict=True)}
        retained = {name: fresh[name] if name in dirty or not retained else retained[name]
                    for name in fresh}
        if [retained[u[2]] for u in uses] != state["rows"]:
            raise ValueError("unsafe sharing")
        state["prices"] = prices(state, uses, (len(slots)+63)//64)
    return states


def source(project, folder, prefix):
    tables = {p.stem: p.read_text() for p in sorted(catalogs.glob("*.bindings"))}
    pick = (catalogs / (project + ".pick")).read_text()
    fields = list(re.finditer(r"\S+", pick))
    owners = fields[0].group()[1:]
    src = (examples / folder / (project + ".forms")).read_bytes()
    pinned(project, src)
    lines = src.decode().splitlines(keepends=True)
    stop = prefix + len(fields) - 1
    compact = "".join(lines[:prefix] + [pick] + lines[stop:])
    ordinary, trace = expand(compact, tables)
    if ordinary.encode() != src:
        raise ValueError("selection no longer reconstructs the ordinary project")
    selected = {}
    for i, field in enumerate(fields[1:], prefix):
        _, group, row = trace[i]
        [(line, (_, module, decl, name))] = forms(lines[i], word=r"[a-zA-Z][a-zA-Z0-9_]*")
        if name != field.group() or owners != group:
            raise ValueError("selector changed")
        selected[name] = [1, field.start()+1, group, row, ".".join(module), ".".join(decl)]
    uses = [[i, m.start()+1, m.group()]
            for i, line in enumerate(lines[stop:], stop+1)
            for m in re.finditer(r"[^\s()]+", line) if m.group() in selected]
    return dict(selectors=selected, uses=uses, states=history(tables, owners, uses))


def focused(report, state, point):
    for i, (line, col, name) in enumerate(report["uses"]):
        if f"{line}:{col}" == point:
            break
    else:
        raise SystemExit(f"no selected use starts at {point}")
    step = report["states"][state]
    current = projections(step["rows"][i])
    return dict(state=state, edit=step.get("edit"), use=report["uses"][i],
                selector=report["selectors"][name], answer=current["answer"],
                provider=current["provider"], reads=current["trace"],
                changes=[key for key, indices in step.get("changes", {}).items() if i in indices])


if __name__ == "__main__":
    projects = {"Cross": ("guarded", 4), "TapeExample": ("draw", 3)}
    if len(sys.argv) not in (2, 4) or sys.argv[1] not in projects:
        raise SystemExit("usage: lookup.py Cross|TapeExample [STATE LINE:COLUMN]")
    project = sys.argv[1]
    report = source(project, *projects[project])
    if len(sys.argv) == 4:
        size = len(report["states"])
        if sys.argv[2] not in map(str, range(size)):
            raise SystemExit(f"choose a state from 0 through {size-1}")
        report = focused(report, int(sys.argv[2]), sys.argv[3])
    print(json.dumps(report))
