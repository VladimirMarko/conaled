"""Check a packet choice without filling the file in place."""
import argparse
import hashlib
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from forms import forms
from packet import index, name


def prepare(raw, detail):
    match list(forms(raw.decode())):
        case [(_, ["need", key, "x"]), first, second, (_, ["review", selected]), *rest]:
            name(key)
        case _:
            raise ValueError("expected need, two calls and review")
    calls = {}
    for line, use in (first, second):
        match use:
            case ["use", label, ref, expr] if ref == key:
                if name(label) in calls:
                    raise ValueError("duplicate call")
                calls[label] = index(expr, "n")
            case _:
                raise ValueError(f"line {line} expects use with {key}")
    if name(selected) not in calls or detail is not None and detail not in calls:
        raise ValueError("unknown label")
    side = "first" if selected == next(iter(calls)) else "second"
    left, right = (f'⟨"{k}", {v}⟩' for k, v in calls.items())
    header = """import Offer
open SquareKit SquareKit.PendingIndex SquareKit.ContextualPacket
open SquareKit.DependentPairTheoryTransport SquareKit.IndependentPacket
"""
    if not rest:
        code = header + f"""
def requirements (k : LanguagePacket.Input) : Plan :=
  ⟨"{key}", k, {left}, {right}⟩
def pending (k : LanguagePacket.Input) (i : Side) := (requirements k).openCall i
"""
        return code, f"missing {key}(x) in N, then payload in B({key}(x))", False
    match rest[0]:
        case _, ["choose", ref, expr] if ref == key:
            k = index(expr, "x")
        case _:
            raise ValueError("expected choose for " + key)
    if expr[0] != "succ":
        raise ValueError("no declaration payload for this index shape")
    if detail:
        print(detail, "at", calls[detail], "needs B", k.replace("(.var m)", calls[detail]))
    code = header + f'def plan : Plan := ⟨"{key}", {k}, {left}, {right}⟩\n'
    if len(rest) == 1:
        return code + "def obligation := Payload plan.base\n", "need B " + k, False
    match rest[1:]:
        case [(_, ["supply", ref, "auto"])] if ref == key:
            r = index(expr[1], "x")
        case [(_, ["supply", ref, ["t", term]])] if ref == key:
            r = index(term, "x")
            if term != expr[1]:
                raise ValueError(f"cannot supply B (.successor {r}), need B {k}")
        case _:
            raise ValueError("expected supply with t for " + key)
    code += f"""def offer : Offer :=
  ⟨share plan .{side} (native _), {r}, designated {r}⟩
"""
    return code, "checked " + selected, True


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--detail")
    parser.add_argument("--revision")
    parser.add_argument("--emit", type=Path)
    try:
        args = parser.parse_args()
    except SystemExit as err:
        sys.exit(1 if err.code else 0)
    try:
        raw = args.source.read_bytes()
        digest = hashlib.sha256(raw).hexdigest()
        print("revision", digest)
        if args.revision is not None and args.revision != digest:
            raise ValueError("stale revision")
        code, message, complete = prepare(raw, args.detail)
        with TemporaryDirectory() as tmp:
            draft = Path(tmp) / "Check.lean"
            draft.write_text(code)
            subprocess.run(["lean", "-j1", "-EhasSorry", draft], check=True)
        if args.emit:
            with args.emit.open("x") as out:
                out.write(code)
        print(message)
        sys.exit(0 if complete else 2)
    except (OSError, RecursionError, ValueError, subprocess.CalledProcessError) as err:
        sys.exit(str(err))
