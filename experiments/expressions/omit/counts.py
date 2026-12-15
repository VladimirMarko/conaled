"""Count complete authored changes over the same imports and previous declarations."""
from pathlib import Path
import re
import sys

import forms
from omit import show


def size(s):
    return len(s.encode()), len(re.findall(r"[a-zA-Z][a-zA-Z0-9]*", s))


def text(ts):
    return "".join(show(t)+"\n" for t in ts)


def entries(label):
    return [t for _, t in forms.forms((Path(sys.argv[1]) / (label+".forms")).read_text())]


seen = set()
for name in ("cancel", "induction", "change", "recover"):
    ref = entries(name)
    for mode in ("", "-wrapper", "-guess", "-via", "-pos", "-select"):
        data = entries(name + mode)
        prefix = len(ref)-1
        assert data[:prefix] == ref[:-1] and data[-1][:-1] == ref[-1][:-1]
        setup = data[prefix:-1]
        body = show(data[-1][-1])
        additional = {(mode, show(t)) for t in setup}
        print(name+mode, size(text(setup)), size(body), size(text(data[prefix:])),
              size(text(data)), "reused", len(additional & seen))
        seen.update(additional)
