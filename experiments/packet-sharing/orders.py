"""Enumerate block permutations independently and check the Lean replay."""
from collections import Counter
from itertools import permutations
import json
from pathlib import Path
import re
import subprocess
from time import perf_counter_ns

from decoder import COLUMNS, FIXED, SWAP, feasible, optimum, widths

NOISE = 1 << 5
TWIN = NOISE | (1 << 9)
BLOCKS = tuple(dict.fromkeys(COLUMNS))


def span(indices):
    reachable = {0}
    for i in indices:
        reachable |= {x ^ COLUMNS[i] for x in reachable}
    return reachable


def decode(order, received):
    """Keep each last-occurrence slot, with the earliest minimum as its content."""
    states = {0: (0, 0)}
    sizes = [1]
    for j, i in enumerate(order):
        alive = span(order[j + 1:])
        candidates = [(s ^ (COLUMNS[i]*b), c + (b != ((received >> i) & 1)), x + (b << i))
                      for s, (c, x) in states.items() for b in (0, 1)]
        states = {}
        for z, c, x in reversed(candidates):
            if z in alive and (z not in states or c <= states[z][0]):
                states[z] = (c, x)
        sizes.append(len(states))
    return sizes, 2*sum(sizes[:-1]), *states[0]


def block_orders(winners):
    cases = []
    for seq in permutations(BLOCKS):
        order = [i for b in seq for i, column in enumerate(COLUMNS) if column == b]
        sizes, tests, score, x = decode(order, NOISE)
        if score != 1 or x not in winners or decode(order, 0)[2:] != (0, 0):
            raise ValueError(order)
        cases.append((max(sizes), tests, x, order))
    for cap, expected in [(2, {}), (4, {TWIN: 28, 0: 12}), (8, {TWIN: 12, 0: 4})]:
        best = min((t for p, t, _, _ in cases if p <= cap), default=None)
        count = Counter(x for p, t, x, _ in cases if p <= cap and t == best)
        if count != expected or best != {2: None, 4: 102, 8: 98}[cap]:
            raise ValueError((cap, best, count))
        print(cap, best, dict(count))
    return cases


def check():
    words = list(feasible())
    price, winners = optimum(words, NOISE)
    if price != 1 or len(winners) != 5 or optimum(words, 0) != (0, {0}):
        raise ValueError("independent assignment problem")
    start = perf_counter_ns()
    cases = block_orders(winners)
    proposals = [min((t, order) for p, t, x, order in cases if p <= cap and x == TWIN)
                 for cap in (4, 8)]
    print("exact proposals", proposals, "enumeration ns", perf_counter_ns() - start)
    source = Path(__file__).with_name("Replay.lean")
    output = subprocess.check_output(["lean", "-EhasSorry", "--run", source], text=True)
    print(output, end="")
    plans = re.findall(r"^plan (\[.*?\]) (\d+) (\[.*?\]) (\[.*?\]) (\d+) ", output, re.M)
    if len(plans) != 5:
        raise ValueError(output)
    if proposals != [(int(plans[i][1]), json.loads(plans[i][0])) for i in (2, 4)]:
        raise ValueError(proposals)
    for entry, expected in zip(plans, [FIXED, SWAP, (4, 102, TWIN), (8, 98, 0), (8, 98, TWIN)]):
        order, tests, sizes, support, score = map(json.loads, entry)
        if sorted(order) != FIXED or widths(words, order) != sizes:
            raise ValueError(entry)
        x = sum(1 << i for i in support)
        if (support != sorted(set(support)) or x not in winners or score != price or
                (sizes, tests, score, x) != decode(order, NOISE)):
            raise ValueError(entry)
        if isinstance(expected, list):
            if order != expected:
                raise ValueError(entry)
        elif (max(sizes), tests, x) != expected or (*expected, order) not in cases:
            raise ValueError(entry)


if __name__ == "__main__":
    check()
