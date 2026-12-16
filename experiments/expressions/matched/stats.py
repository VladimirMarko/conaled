"""Measure saved source independently of model tokens and machine time."""
from pathlib import Path
from grade import scan


def parts(mode, data):
    head, mark, body = data.partition("=" if mode == "alike" else ":=")
    return scan(head + mark), scan(body)


def edits(first, second):
    row = list(range(len(second) + 1))
    for x in first:
        previous, row = row, [row[0] + 1]
        for j, y in enumerate(second):
            row.append(min(row[-1] + 1, previous[j+1] + 1, previous[j] + (x != y)))
    return row[-1]


def counts(path):
    return len(scan(path.read_text()))


for mode in ("lean", "alike", "slean"):
    last = None
    for stage in ("first", "second"):
        for entry in sorted((Path("runs") / stage / mode).glob("[123]")):
            src = entry / "answer"
            head, body = parts(mode, src.read_text())
            status = "pass" if (entry / "feedback").read_bytes() == b"accepted\n" else "fail"
            delta = (edits(last[0], head), edits(last[1], body)) if last else ("-", "-")
            print(mode, stage, entry.name, status, src.stat().st_size, counts(src),
                  len(head), len(body), *delta)
            if status == "pass":
                last = head, body

for stage in ("first", "second"):
    print("bundled", stage, *(counts(Path(stage) / part) for part in ("helpers", "lets", "term")))
