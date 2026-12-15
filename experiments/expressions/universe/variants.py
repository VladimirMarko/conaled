"""Keep the same clients while varying how each reference selects levels."""
from pathlib import Path
import sys

source = Path(sys.argv[1])
out = Path(sys.argv[2])
direct = (source / "direct.forms").read_text()
for mode, replacements in [
        ("adapters", ["noneSmall", "noneLarge", "pairSL", "pairLS", "pickSL", "pickLS"]),
        ("implicit", ["eliminateNone"]*2 + ["pairAt"]*2 + ["pickAt"]*2)]:
    text = direct
    for old, new in zip(["noneAtS", "noneAtL", "pairAtSL", "pairAtLS", "pickAtSL", "pickAtLS"],
                        replacements):
        text = text.replace(old, new)
    names, body = text.split("\n", 1)
    names = " ".join(dict.fromkeys(names[1:-1].split()))
    (out / (mode+".forms")).write_text("("+names+")\n"+body)
