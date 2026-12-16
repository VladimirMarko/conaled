"""Exercise the reader on new finite sequences with no change to Lean support."""
from certificate import obligation
from recognize import require, unary


def chain(names):
    rows = [".leaf .appendEmpty", ".leaf .flip", ".seq 1 1", ".call 1"]
    keys = {"clean": 0, "backwards": 1, "cancel": 2, "proxy": 3}
    require(len(names) > 0, "expected a use")
    rows.append(f".call {keys[names[0]]}")
    for name in names[1:]:
        rows.append(f".seq {len(rows) - 1} {keys[name]}")
    return rows


def client(names):
    expr = "w"
    for n in names:
        require(n in {"clean", "proxy", "cancel"}, "unsupported use")
        expr = f"({n} {expr})"
    return f"import Foundation\n@[noinline] def added (w : Bits) : Bits := {expr}\n"


def check(names, text, title):
    uses = unary(text, "added")
    require(uses == ["backwards" if n == "proxy" else n for n in names], "changed use order")
    expected = "⟨.backwards,0⟩" if names.count("proxy") % 2 else "⟨.same,0⟩"
    return obligation(title, chain(names), chain(uses), expected)
