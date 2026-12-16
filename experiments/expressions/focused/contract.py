"""Pin the statement independently of how its cases are introduced."""
from pathlib import Path
import sys

import forms


def parse(path):
    return [entry for _, entry in forms.forms(path.read_text(), word=r"[a-zA-Z][a-zA-Z0-9_]*")]


def valid(original, proposal):
    before, after = parse(original), parse(proposal)
    if not after or before[:-1] != after[:-1] or len(after[-1]) != 5:
        return False
    tag, name, args, result, proof = after[-1]
    if tag != "prove" or name != "structural" or not isinstance(args, list):
        return False
    if not isinstance(proof, list) or not proof or proof[0] != "ind":
        return False
    while isinstance(result, list) and len(result) == 3 and result[0] == "all":
        if not isinstance(result[1], list) or not result[1]:
            return False
        args = args + result[1]
        result = result[2]
    s, predicate, var, op, _, _ = before[-1][2]
    return args == [s, predicate, ["X", "U"], ["e", ["Raw", "s", "X"]], var, op] and result == ["P", "X", "e"]


if __name__ == "__main__":
    try:
        if not valid(Path(sys.argv[1]), Path(sys.argv[2])):
            sys.exit("check structural, parameter order, exact case types, conclusion and use of ind")
    except (IndexError, ValueError, OSError) as error:
        sys.exit(str(error))
