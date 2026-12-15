"""Produce ordinary source edits independently of the selection checker."""
from copy import deepcopy
from pathlib import Path
import sys

import assist
from forms import forms, translate
from omit import show


def parse(text):
    return next(forms(text))[1]


def write(path, entries):
    path.write_text("".join(show(t) + "\n" for t in entries))


def generate(reference, out):
    original = [t for _, t in forms(reference.read_text())]
    mask = deepcopy(original)
    mask[-1][-1] = parse(
        "(fn ((t X)) (chain guess guess guess guess (cross guess guess guess guess guess (cb t)) guess))"
    )
    write(out / "mask.forms", mask)
    write(out / "exact.forms", original)
    (out / "original").mkdir()
    write(out / "original/draft.forms", original)
    body = original[-1][-1][-1]
    left = body[-2]
    wrong = deepcopy(body)
    wrong[-2][-1] = ["other", "t"]
    for name in ("other", "swap", "insert", "capture", "twice", "decoy", "free", "gone"):
        entries = deepcopy(original)
        ctx = entries[-1][2]
        term = entries[-1][-1][-1]
        if name == "other":
            term[-2:] = wrong[-2:]
        elif name == "swap":
            ctx[8], ctx[11] = ctx[11], ctx[8]
        elif name in ("insert", "capture"):
            ctx.insert(9, ["twin", ctx[8][1]])
            if name == "capture":
                term[-2][-1] = ["twin", "t"]
        elif name in ("twice", "decoy"):
            reverse = ["symmetry", "A", ["a", "t"], ["c", "t"], left]
            term[-1] = ["chain", "A", ["c", "t"], ["a", "t"], ["e", "t"],
                        reverse, body if name == "twice" else wrong]
        elif name == "free":
            term[-1][-1] = parse("(symmetry A (d t) (e t) (symmetry A (e t) (d t) (ed t)))")
        elif name == "gone":
            term[-2] = parse("(chain A (a t) (b t) (c t) (ab t) (symmetry A (c t) (b t) (cb t)))")
        site = out / name
        site.mkdir()
        write(site / "expanded.forms", entries)
        raw = (site / "expanded.forms").read_bytes()
        (site / "draft.forms").write_bytes(raw)
        assist.project(site, "ordinary", translate(raw))


if __name__ == "__main__":
    generate(Path(sys.argv[1]), Path(sys.argv[2]))
