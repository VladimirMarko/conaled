"""Generate endpoint files independently from the Lean history commands."""
from copy import deepcopy
from pathlib import Path
import sys

from forms import forms, translate
from omit import show
import assist


base, out = map(Path, sys.argv[1:])
source = [x for _, x in forms((base / "original/draft.forms").read_text())]
raw = [x for _, x in forms((base / "via/draft.forms").read_text())]


def write(name, entries, ordinary=True):
    d = out / name
    d.mkdir()
    text = "".join(show(t) + "\n" for t in entries)
    (d / "draft.forms").write_text(text)
    if ordinary:
        (d / "expanded.forms").write_text(text)
        assist.project(d, "ordinary", translate(text.encode()))


write("original", source)
for key in ("double", "duplicate", "outer", "composed", "free"):
    current = deepcopy(source)
    params, body = current[-1][2], current[-1][-1]
    t = body[-1]
    a, e, c = (["a", "t"], ["e", "t"], ["c", "t"])
    back = ["symmetry", "A", a, e, t]
    if key == "double":
        body[-1] = ["symmetry", "A", e, a, back]
    elif key == "duplicate":
        body[-1] = ["chain", "A", a, e, e, t, ["chain", "A", e, a, e, back, t]]
    elif key == "outer":
        params.insert(1, ["fresh", "Small"])
    elif key == "free":
        t[-1] = ["symmetry", "A", e, c, ["symmetry", "A", c, e, t[-1]]]
    elif key == "composed":
        params.insert(9, ["twin", params[8][1]])
        left = t[-2]
        body[-1] = t[:-1] + [["chain", "A", c, a, e, ["symmetry", "A", a, c, left], t]]
    write(key, current)

raw[-1][2].insert(9, ["twin", raw[-1][2][8][1]])
write("moved", raw, False)
