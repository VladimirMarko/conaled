"""Propose a packet route. Only the independently checked Lean term counts."""
import argparse
import itertools
import json
from pathlib import Path
import subprocess


def parse(text, holes=False):
    def read():
        key = next(tokens, None)
        if key == "+":
            return read(), read()
        if key in ("a", "b", "c") or holes and key == "?":
            return key
        raise ValueError("expected a, b, c or binary +")

    tokens = iter(text)
    tree = read()
    if next(tokens, None) is not None:
        raise ValueError("trailing programs")
    return tree


def leaves(tree):
    if isinstance(tree, str):
        return tree
    return leaves(tree[0]) + leaves(tree[1])


def lean(tree):
    if isinstance(tree, str):
        return "." + tree
    return "(.app " + lean(tree[0]) + " " + lean(tree[1]) + ")"


def terms(n):
    if n == 1:
        yield from "abc"
    for k in range(1, n):
        for x in terms(k):
            for y in terms(n-k):
                yield "+" + x + y


def attempts(strategy, proposal):
    if proposal is not None:
        yield proposal
    elif strategy == "repeat":
        yield from itertools.repeat("a")
    else:
        yield "a"  # duplicate the first derivation
        for n in itertools.count(1):
            yield from terms(n)


def limit(spec):
    pin = {"any": "none", "project": "some .project", "raw": "some .raw"}[spec["pin"]]
    return f'⟨{spec["tokens"]},{spec["calls"]},{pin}⟩'


def check_spec(s):
    if type(s["turn"]) is not bool or s["provider"] not in ("forward", "backward"):
        raise ValueError("turn or provider")
    if any(type(s[k]) is not int or s[k] < 0 for k in ("tokens", "calls")):
        raise ValueError("expected natural limits")
    limit(s)
    if sorted(s["env"]) != list("abc"):
        raise ValueError("context permutation")
    if s["pattern"].count("?") != 1:
        raise ValueError("one contextual hole required")
    parse(s["pattern"], True)


# Tiny index of reader characterizations. The kernel checks the use in realizes.
INDEX = {"fields": ("Realize.reader via Promises.fields_iff", ("cab", "bac"))}


def propose(args):
    s = json.loads(args.request.read_text())
    check_spec(s)
    if s["view"] == "length-only-input":
        print("impossible for fields from payload length alone: Realize.collapsed_input")
        return
    law, goals = INDEX[s["view"]]
    logical = goals[s["turn"]]
    physical = logical if s["provider"] == "forward" else logical[::-1]
    print("index entries", len(INDEX), "hit", law, "goal", logical, "target requires", physical)
    print("open Expr(a,b,c) in", s["pattern"], "and order proof; shared count must meet", limit(s))
    print("hole context", s["env"])
    if args.save:
        args.save.write_text(json.dumps(s, sort_keys=True) + "\n")
        return
    row = args.row
    if row is None:
        row = subprocess.check_output(
            ["lean", "-j2", "--run", "SelectSize.lean", str(s["tokens"]), str(s["calls"]),
             s["pin"], str(args.fuel)], text=True).strip()
        print("count rows charged", min(3, args.fuel), "of 3 from 6 pairs", row)
    if row in ("excluded", "unknown"):
        print(row, "within three count rows")
        return
    if row not in ("direct", "remote", "saved"):
        raise ValueError("count route")
    seen = set()
    for j, term in enumerate(itertools.islice(attempts(args.strategy, args.term), args.fuel), 1):
        tree = parse(term)
        renamed = term.translate(str.maketrans("abc", s["env"]))
        actual = leaves(parse(s["pattern"].replace("?", renamed)))
        seen.add(term)
        if args.term is None and actual != physical:
            continue
        print("proposal", term, "prior failures", j-1, "distinct including proposal", len(seen))
        # Apply the one-hole context simultaneously. Other variables in the
        # surrounding pattern must remain fixed, including b.
        def fill(node):
            if node == "?":
                return "(plug " + lean(tree) + "".join(" ." + x for x in s["env"]) + ")"
            if isinstance(node, str):
                return lean(node)
            return "(.app " + fill(node[0]) + " " + fill(node[1]) + ")"
        expr = fill(parse(s["pattern"], True))
        ty = f'Solution {str(s["turn"]).lower()} {s["provider"]} {limit(s)}'
        text = f"""import Meeting
open Realize Segment Examples.JointChoices
def answer : {ty} :=
  ⟨{expr}, {row}, by decide, by decide⟩
#check meets answer
#check ordinary answer
#check backward_law answer
"""
        # Decide on the actual fields, not projections out of the structure.
        with args.output.open("x") as out:
            out.write(text)
        print("proposal bytes", len(text.encode()), "requires Lean replay")
        return
    print("unknown wiring, distinct", len(seen))


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("request", type=Path)
    p.add_argument("--save", type=Path)
    p.add_argument("--output", type=Path, default=Path("Proposed.lean"))
    p.add_argument("--fuel", type=int, default=100)
    p.add_argument("--strategy", choices=["repeat", "trees"], default="trees")
    p.add_argument("--term")
    p.add_argument("--row", choices=["direct", "saved", "remote"])
    args = p.parse_args()
    if args.fuel < 0:
        p.error("fuel must be natural")
    propose(args)
