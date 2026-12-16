"""Reuse the matched grader, varying only groups outside the selected call."""
from pathlib import Path
import os
import shutil
import sys

from grade import check, require
from spine import calls


def submit(home, mode, target, output):
    lean = mode == "lean"
    require(lean or mode == "slean", mode)
    for f in ("starter", "answer"):
        shutil.copy(home / f, output)
    for f in ("Root.olean", "surface.py", "Gold.olean"):
        shutil.copy(target / f, output)
    shutil.copy(target.parent / (mode + ".sig"), output)
    local = output / "geometry"
    local.mkdir()
    os.chdir(output)
    os.environ["LEAN_PATH"] = str(output) + ":" + os.environ["LEAN_PATH"]
    s = output / "answer"
    require(s.stat().st_size <= 8192, "source too large")
    groups = calls(s.read_text().partition(":=")[2], lean)
    # Let the original check accept the author's own grouping.
    # The independent Gold still fixes all transport steps.
    (local / "path").write_text(" ".join(groups))
    (local / "uses").write_text(str(sum(len(g) == 2 for g in groups)))
    check(output, mode, local, output)
    at = 1
    for group in groups:
        if at == int((target / "position").read_text()) and len(group) == 2:
            return
        at += len(group)
    raise ValueError("the marked call was lost")


if __name__ == "__main__":
    _, source, syntax, spec, work = sys.argv
    try:
        submit(Path(source).resolve(), syntax, Path(spec).resolve(), Path(work).resolve())
    except ValueError as error:
        sys.exit(str(error))
    print("accepted")
