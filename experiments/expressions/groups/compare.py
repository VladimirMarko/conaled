"""Construct independent inputs to the existing project admission route."""
from pathlib import Path
import json
import sys

from groups import expand
from selection import check

here = Path(__file__).resolve().parent
examples = Path("experiments/expressions")
catalog = {p.stem: p.read_text() for p in sorted(here.glob("*.bindings"))}


def save(directory, name, text):
    directory.mkdir(parents=True, exist_ok=True)
    (directory / name).write_text(text)


def exercise(root, name, project, first, size, group):
    path = examples / project / f"{name}.forms"
    lines = path.read_text().splitlines(keepends=True)
    selected = (here / f"{name}.pick").read_text()
    compact = "".join(lines[:first] + [selected] + lines[first+size:])
    result, origins = expand(compact, catalog)
    assert result.encode() == path.read_bytes()
    assert origins == ([(i+1, "", 0) for i in range(first)] +
                       [(first+1, group, i+1) for i in range(size)] +
                       [(i+2, "", 0) for i in range(first, len(lines)-size)])
    save(root / "selected", path.name, result)
    save(root / "selected", name + ".trace", json.dumps(origins))
    save(root / "selected", name + ".source", compact)
    print(name, len(result.encode()), len(compact.encode()), len(selected.encode()))
    extra = catalog | {group: catalog[group] + "(library (Init) (Nat) s)\n"}
    assert expand(compact, extra) == (result, origins)
    if group == "Tape":
        return
    forward = result.replace("(Feedback) (Feedback lift)", "(Forward) (Forward lift)")
    forward = forward.replace("(Feedback) (Feedback accumulated)", "(Forward) (Forward accumulated)")
    save(root / "forward", path.name, forward)
    specialized = "".join(line for line in lines if not line.endswith(
        (" zip)\n", " ref)\n", " accumulated)\n")))
    specialized = "(library (Totals) (Totals running) running)\n(library (Totals) (Totals law) law)\n" + specialized
    specialized = specialized[:specialized.index("(def count ")] + (
        "(def sums () (Stream N) (running totals))\n"
        "(prove sumLaw () (Eq sums (fn ((n N)) (sum (map totals (range n)))))\n"
        "  (law totals))\n")
    save(root / "private", path.name, specialized)


if __name__ == "__main__":
    check()
    root = Path(sys.argv[1])
    exercise(root, "Cross", "guarded", 4, 26, "Counter")
    exercise(root, "Rapid", "guarded", 6, 26, "Counter")
    exercise(root, "TapeExample", "draw", 3, 24, "Tape")
