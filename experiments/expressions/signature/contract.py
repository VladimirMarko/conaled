from pathlib import Path
import sys

import forms


def parse(path):
    return [entry for _, entry in forms.forms(Path(path).read_text(), word=r"[a-zA-Z][a-zA-Z0-9_]*")]


before, after = map(parse, sys.argv[1:])
if (not after or before[:-1] != after[:-1] or after[-1][:-1] != before[-1][:-1]
        or len(after[-1]) != 5 or after[-1][0] not in ("prove", "def")):
    sys.exit("only the final body may change")
