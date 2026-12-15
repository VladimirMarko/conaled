"""Compare all clients after parsing with the ordinary source grammar."""
from pathlib import Path
import sys

import forms
from omit import show


def parse(path):
    return [t for _, t in forms.forms(path.read_text())]


def size(ts):
    return sum(len(show(t))+1 for t in ts)


def counts(folder, labels):
    for name in labels:
        data = parse(folder / (name+".forms"))
        print(name, size(data), size([t for t in data if t[:2] != ["omit", "join"]]),
              len(show(data[-1][-1])))


transfer = Path(sys.argv[1])
counts(transfer, ("ordinary", "guess", "via", "pos", "altered"))
