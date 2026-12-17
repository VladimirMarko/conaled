"""Compare a trial submission with the fixed starter and count operand uses."""
from pathlib import Path
import sys

import forms


def parse(path):
    return [entry for _, entry in forms.forms(path.read_text())]


def shape(term):
    match term:
        case ["lower" | "upper" as op, "s", a, b]:
            return [op] + shape(a) + shape(b)
        case "a" | "b" | "c":
            return [term]
        case _:
            raise ValueError("unexpected expression")


def verify(start, proposal):
    before = parse(start)
    after = parse(proposal)
    if before[:-1] != after[:-1] or before[-1][:-1] != after[-1][:-1]:
        raise ValueError("changed imports or statement")
    names = shape(after[-1][-1])
    if sorted(names) != ["a", "b", "c", "lower", "upper"]:
        raise ValueError("each name is required once")
    return names[0]


if __name__ == "__main__":
    print(verify(*map(Path, sys.argv[1:])))
