"""Contrast a lexical change with applicability in two small type contexts."""
import json
from pathlib import Path
import subprocess
import sys


def resolve(which):
    return json.loads(subprocess.check_output(
        [sys.executable, "-B", sys.argv[1], which], text=True))


def probe(data, state, index, goal, apply):
    origin = data["states"][state]["rows"][index][0]
    candidate = {"Counter:Init/Bool.true@8": "Bool.true",
                 "Tape:Init/Option.some@3": "Option.some"}[origin]
    path = Path("Applicability.lean")
    path.write_text(f"def test : {goal} := {candidate}{apply}\n")
    check = subprocess.run(["lean", "-j1", "-EhasSorry", path], text=True,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    expected = "Function expected" if apply else "Type mismatch"
    if check.returncode != 0 and (check.returncode != 1 or f"error: {expected}" not in check.stdout):
        raise RuntimeError(check.stdout)
    print(data["uses"][index], origin, goal, check.returncode)
    return check.returncode == 0


if not __debug__:
    raise RuntimeError("enable assertions")
cross = resolve("Cross")
tape = resolve("TapeExample")
assert cross["selectors"]["yes"] == [1, 44, "Counter", 8, "Init", "Bool.true"]
assert tape["selectors"]["yes"] == [1, 16, "Tape", 3, "Init", "Option.some"]
i = cross["uses"].index([33, 38, "yes"])
j = tape["uses"].index([40, 18, "yes"])
assert len(cross["states"][1]["changes"]["recheck"]) == 50
assert len(cross["states"][1]["changes"]["answer"]) == 4
assert probe(cross, 0, i, "Bool", "")
assert not probe(cross, 1, i, "Bool", "")
assert probe(tape, 0, j, "Option Bool", " true")
assert not probe(cross, 0, i, "Option Bool", " true")
k = tape["uses"].index([58, 31, "start"])
change = tape["states"][-1]["changes"]
assert change["provider"] == [k] and change["answer"] == []
print(tape["states"][0]["rows"][k][0], "->", tape["states"][-1]["rows"][k][0])
