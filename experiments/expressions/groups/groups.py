"""Explicit selections from single-line import inventories, before project admission."""
from forms import forms


def inventory(group, text):
    items = {}
    for number, line in enumerate(text.splitlines(), 1):
        match list(forms(line, word="[a-zA-Z][a-zA-Z0-9_]*")):
            case [(1, ["library", [_, *_], [_, *_], str(alias)])]:
                if alias in items:
                    raise ValueError(f"{group}:{number}: duplicate {alias}")
                items[alias] = (number, line)
            case _:
                raise ValueError(f"{group}:{number}: expected a library binding")
    return items


def expand(source, catalog):
    tables = {name: inventory(name, text) for name, text in catalog.items()}
    selected = {}
    output = []
    trace = []
    for number, line in enumerate(source.splitlines(keepends=True), 1):
        if not line.startswith("@"):
            output.append(line)
            trace.append((number, "", 0))
            continue
        parts = line[1:].split()
        if len(parts) < 2:
            raise ValueError(f"line {number}: expected group and members")
        group, *names = parts
        for name in names:
            if name not in tables.get(group, {}):
                raise ValueError(f"line {number}: unknown {group}.{name}")
            if name in selected:
                raise ValueError(f"line {number}: duplicate {name} first at {selected[name]}")
            selected[name] = (number, group)
            row, binding = tables[group][name]
            output.append(binding + "\n")
            trace.append((number, group, row))
    return "".join(output), trace
