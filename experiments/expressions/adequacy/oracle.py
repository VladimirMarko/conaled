"""Reconstruct the consumer's checks directly from observable fields."""
import itertools
import json
import sys


def decode(line):
    parser = json.JSONDecoder()
    rest = line.split(" ", 1)[1]
    while rest.strip():
        item, end = parser.raw_decode(rest.lstrip())
        yield item
        rest = rest.lstrip()[end:]


def check(condition, row):
    if not condition:
        raise ValueError(row)


def packets(lines):
    bits = [tuple(w) for n in range(3) for w in itertools.product([False, True], repeat=n)]
    missing = {t for t in itertools.product(bits, repeat=3) if sum(map(len, t)) <= 2}
    mismatch = 0
    for line in lines:
        if not line.startswith("words "):
            continue
        x, y, z, good, wrong = map(tuple, decode(line))
        missing.remove((x, y, z))
        i = len(z)
        j = i + len(x)
        check((good[:i], good[i:j], good[j:]) == (z, x, y), line)
        check(len(good) == len(wrong), line)
        mismatch += wrong != good
    check(not missing and mismatch == 2, (missing, mismatch))


def clocks(lines):
    rows = [list(decode(line)) for line in lines if line.startswith("count ")]
    check(len(rows) == 6, rows)
    for n, (data, first, second) in enumerate(rows):
        for delay, cost in [(False, first), (True, second)]:
            ticks, values = 0, []
            while len(values) < n:
                ticks += 1
                if not delay or ticks % 2 == 0:
                    values.append(len(values))
            check((values, ticks) == (data, cost), (n, delay))


with open(sys.argv[1], encoding="utf-8") as packets_file:
    packets(packets_file)
with open(sys.argv[2], encoding="utf-8") as clocks_file:
    clocks(clocks_file)
print("31 fitting packets, two order violations and six pairs of clocks verified")
