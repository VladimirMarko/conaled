"""Generate a check against an emitted #1322 module. No intent is assumed."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path("scripts").resolve()))
import forms


def installed(path):
    raw = path.read_bytes()
    entries = list(forms.forms(raw.decode(), word="[a-zA-Z][a-zA-Z0-9_]*"))
    aliases = {}
    for line, entry in entries[:-1]:
        match entry:
            case ["library", ["Summary"], ["Segment", ("carry" | "roll") as name], alias]:
                aliases[alias] = name
    line, link = entries[-1]
    if link[:2] != ["def", "link"]:
        raise ValueError("expected a link definition")

    def decode(expr, site):
        match expr:
            case "a" | "b" | "c":
                return "." + expr
            case [alias, "s", left, right] if alias in aliases:
                name = aliases[alias]
                print(f"{line} {site}: {alias} via Segment.{name}_read")
                x = decode(left, site + ".1")
                y = decode(right, site + ".2")
                if name == "roll":
                    x, y = y, x
                return f"(.app {x} {y})"
            case _:
                raise ValueError("outside the binary word fragment")

    return f'''import Order
import AuthorFile_Client

namespace Segment
open Projects.P_Client FirstOrderCompiler

theorem pinned : sourceHex = "{raw.hex()}" := rfl

def submitted : Expr := {decode(link[-1], "root")}

theorem installed (s : Word) (x y z : Summary s) :
    user_link s x y z = submitted.summary s x y z := rfl

theorem faithful (k : Provider) (s : Word) (x y z : Summary s)
    (t : List Ty) (tail : StackMachine.Stack (Summary s) t) :
    execute k submitted s x y z t tail = (user_link s x y z, tail) := by
  rw [executed, installed]

#eval submitted.order
#eval forward.explain submitted
#eval forward.listing submitted
#eval backward.explain submitted
#eval backward.listing submitted

end Segment
'''


if __name__ == "__main__":
    source, dest = map(Path, sys.argv[1:])
    dest.write_text(installed(source))
