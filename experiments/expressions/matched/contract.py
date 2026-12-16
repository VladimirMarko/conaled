"""Require a genuine change of loop order before releasing either stage."""
from pathlib import Path


def check(stage):
    groups = Path(stage, "path").read_text().split()
    word = "".join(groups)
    if not (6 <= len(word) <= 12 and set(word) == set("pqrst")):
        raise ValueError("expected six to twelve steps using every path")
    if sum(len(g) == 2 for g in groups) < 2:
        raise ValueError("expected at least two earlier calls")
    return word


first, second = map(check, ("first", "second"))
forget = str.maketrans("st", "yy")
if (first == second or first.translate(forget) != second.translate(forget)
        or first.count("s") != second.count("s")):
    raise ValueError("expected a reordering of same-endpoint loops")
