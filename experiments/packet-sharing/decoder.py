"""Cross-check execution against all assignments and summarize Lean interpreter timings."""
import json
from pathlib import Path
import re
from statistics import median
import subprocess

COLUMNS = [1]*5 + [2]*5 + [4, 4, 7, 7, 3, 3, 5]
FIXED = list(range(len(COLUMNS)))
SWAP = FIXED.copy()
SWAP[0], SWAP[5] = SWAP[5], SWAP[0]


def feasible():
    for x in range(1 << len(COLUMNS)):
        total = 0
        for i, col in enumerate(COLUMNS):
            if x & (1 << i):
                total ^= col
        if not total:
            yield x


def optimum(words, received):
    distance = min((x ^ received).bit_count() for x in words)
    return distance, {x for x in words if (x ^ received).bit_count() == distance}


def widths(words, order):
    prefixes = [set() for _ in range(len(order) + 1)]
    for x in words:
        total = 0
        prefixes[0].add(total)
        for cut, i in enumerate(order, 1):
            if x & (1 << i):
                total ^= COLUMNS[i]
            prefixes[cut].add(total)
    return [len(s) for s in prefixes]


def compare(words, order, expected, n):
    program = Path(__file__).with_name("Timer.lean")
    args = (["swap"] if order == SWAP else []) + (["repeat"] if n == 16 else [])
    raw = subprocess.check_output(["lean", "-EhasSorry", "--run", program, *args], text=True)
    header = re.search(r"widths := (\[.*?\]),\s*calls := (\d+),\s*assignment := (\[.*?\]),"
                       r"\s*mismatches := (\d+) \} setup=(\d+) check=(\d+) changed=(\d+)", raw)
    sizes = widths(words, order)
    score, winners = optimum(words, 1 << 5)
    if (not header or json.loads(header[1]) != sizes or int(header[2]) != 2*sum(sizes[:-1])
            or json.loads(header[3]) != expected or int(header[4]) != score
            or score != 1 or len(winners) != 5 or sum(1 << i for i in expected) not in winners):
        raise ValueError(raw)
    times = re.findall(rf"^{n} rebuild=(\d+) retained=(\d+) report=(\d+)$", raw, re.MULTILINE)
    if len(times) != 5:
        raise ValueError(raw)
    print(order[0], n, max(sizes), header[2], expected, *header.groups()[-3:],
          *(median(map(int, col)) for col in zip(*times)))


if __name__ == "__main__":
    code = list(feasible())
    if optimum(code, 0) != (0, {0}):
        raise ValueError("zero input")
    print("first n peak tests support setup replay changed rebuild retained report (ns)")
    for permutation, support in ((FIXED, [5, 9]), (SWAP, [])):
        for demand in (1, 16):
            compare(code, permutation, support, demand)
