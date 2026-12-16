"""Negative controls at the selection and project boundaries."""
from compare import catalog, expand, save, here
from pathlib import Path
import sys

batch = Path(sys.argv[1])
root = batch / "mutations"
compact = (batch / "selected/Cross.source").read_text()


def rejected(text, table, reason):
    try:
        expand(text, table)
    except ValueError as error:
        if reason not in str(error):
            raise
        print(error)
        return
    raise AssertionError(reason)


rejected("@Tape yes\n@Counter yes\n", catalog, "duplicate yes")
rejected("@Counter yes\n@Tape yes\n", catalog, "duplicate yes")
short = catalog["Counter"].splitlines(keepends=True)[:-1]
rejected(compact, catalog | {"Counter": "".join(short)}, "unknown Counter.accumulated")
missing, _ = expand(compact.replace(" lift accumulated\n", " lift\n"), catalog)
save(root, "Missing.forms", missing)
selected, _ = expand(compact, catalog)
save(root, "Wrong.forms", selected.replace("(Feedback) (Feedback lift)", "(Init) (Feedback lift)"))
tape = (batch / "selected/TapeExample.forms").read_text()
routed = tape.replace("(Interface) (SingleDraw start)", "(Steps) (SingleDraw start)")
assert routed != tape
save(root, "TapeExample.forms", routed)
original = (here / "Forward.lean").read_text()
stale = original.replace("Feedback.lift f s", "fun i => f (s (i+1))")
assert stale != original
save(root, "Forward.lean", stale)

# Same local spelling, same constant, different route.
source = (batch / "selected/TapeExample.source").read_text()
table = catalog["Tape"].replace("(Interface) (SingleDraw start)", "(Steps) (SingleDraw start)")
expansion, trace = expand(source, catalog | {"Tape": table})
assert expansion == routed
assert trace == expand(source, catalog)[1]
assert expansion != tape

# A correct result is insufficient to validate a claim about its origin.
def check_record(source, tables, emitted, claimed):
    regenerated, actual = expand(source, tables)
    return regenerated == emitted and actual == claimed


assert check_record(source, catalog, tape, trace)
assert not check_record(source, catalog, tape, trace[::-1])
assert not check_record(source, catalog | {"Tape": table}, tape, trace)
