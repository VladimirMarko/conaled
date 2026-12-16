"""Independent endpoints for the predicate request."""
from copy import deepcopy
from pathlib import Path
import subprocess
import sys

from forms import forms
from omit import show


out = Path(sys.argv[1])
entries = [x for _, x in forms((out / "predicate/draft.forms").read_text())]


def build(key):
    draft = out / (key + ".forms")
    draft.write_text("".join(show(e) + "\n" for e in entries))
    subprocess.run([sys.executable, "omit.py", str(draft), "--offer", str(out / key)], check=True)


proof = entries[-1]
params, tag, call = proof[2:]
call[-1][-1] = "v"
build("rightOnly")
params[-2], params[-1] = params[-1], params[-2]
build("swapUV")
big = ["Both", tag, tag]
both = ["pair", tag, tag, call, deepcopy(call)]
proof[-2:] = big, both
build("larger")
params.append(["collapse", ["all", [["z", big]], tag]])
proof[-2:] = tag, ["collapse", both]
build("under")
both[-1][-2][-1] = "v"
build("badRight")
params[-1] = ["t", ["P", "y"]]
proof[-1] = call
call[-2] = "t"
build("lost")
