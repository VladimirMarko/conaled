"""Find the nearest named application enclosing an exactly mapped error."""
import json
from pathlib import Path
import sys

from focus import display, signature, sites, verified


def enclosing(spans, key):
    if key not in spans:
        return None
    row, start, end = key
    choices = []
    for (line, left, right), (i, j, label) in spans.items():
        if row == line and left <= start and end <= right and label.endswith(" (application)"):
            choices.append((right - left, label.split()[0], i, j))
    if choices:
        return min(choices)[1:]


def nearby(root):
    meta = verified(root)
    unit = meta["unit"]
    if not unit or not meta.get("status"):
        return []
    generated = (root / unit).read_text()
    spans = sites((root / meta["source"]).read_text(), generated)
    # A local head can share a spelling with a later use declaration.
    # Only the mapped leaf at this occurrence establishes a global call.
    rows = generated.splitlines()
    globals_at = {site for (line, start, end), site in spans.items()
                  if rows[line - 1][start:end].startswith("_root_.")}
    result = []
    for message in map(json.loads, (root / "messages").read_text().splitlines()):
        if message["severity"] != "error" or message["fileName"] != unit:
            continue
        start, end = message["pos"], message.get("endPos")
        if end and end["line"] == start["line"]:
            entry = enclosing(spans, (start["line"], start["column"], end["column"]))
            if entry and (entry[1], entry[2], entry[0]) in globals_at and entry not in result:
                result.append(entry)
    return result


def show(root):
    status = display(root)
    seen = set()
    for name, line, column in nearby(root):
        print(f"application {line}:{column} {name}")
        if name not in seen:
            seen.add(name)
            try:
                signature(root, name)
            except ValueError as error:
                print("signature unavailable", error)
    return status


if __name__ == "__main__":
    try:
        sys.exit(show(Path(sys.argv[1])))
    except (OSError, ValueError, IndexError) as error:
        print(error, file=sys.stderr)
        sys.exit(2)
