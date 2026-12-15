"""Print explicit level arguments on the imported names of this trial."""
from pathlib import Path
import sys
import forms

data = forms.translate(Path(sys.argv[1]).read_bytes()).decode()
data = data.replace("import Examples.ExpressionLibrary", "import Library")
for tag, target in (("noneAt", "eliminateNone"), ("pairAt", "pairAt"),
                    ("pickAt", "pickAt"), ("liftAt", "viaLift")):
    for suffix in ("S", "L", "SL", "LS", "SS"):
        levels = ",".join(str("SL".index(c)) for c in suffix)
        data = data.replace("Author.«"+tag+suffix+"»", "Author.«"+target+"».{"+levels+"}")
print(data, end="")
