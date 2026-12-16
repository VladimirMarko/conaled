"""Read one dependent packet declaration with two labelled applications."""
import argparse
import hashlib
from pathlib import Path
import sys

from forms import forms


def name(x):
    if not isinstance(x, str):
        raise ValueError("expected name")
    return x


def index(term, owner):
    match term:
        case str() if term == owner:
            return "(.var m)"
        case ["succ" | "double" as op, arg]:
            head = "successor" if op == "succ" else "double"
            return f"(.{head} {index(arg, owner)})"
        case _:
            raise ValueError(f"expected an index in {owner}, found {term}")


def read(data):
    rows = list(forms(data.decode()))
    match rows:
        case [(_, ["require", key, [[x, "N"], [p, ["B", base]]],
                   ["snd", ["pack", arg, val]]]),
              first, second, (_, ["review", chosen]), *rest]:
            if name(x) == name(p) or arg != base or val != p:
                raise ValueError("projection does not match dependent telescope")
        case _:
            raise ValueError("expected ordered telescope, two uses and review")
    code = index(base, x)
    print(f"{key} in {x}:N, {p}:B({code}), need snd(pack({code}, {p}))")
    calls = {}
    for line, row in (first, second):
        match row:
            case ["use", label, ref, [[binder, expr], [payload, "value"]]] if (
                ref == key and binder == x and payload == p
            ):
                if name(label) in calls:
                    raise ValueError(f"duplicate application {label}")
                calls[label] = line, index(expr, "n")
            case _:
                raise ValueError(f"line {line} expects {key}, {x} then {p} lifted to value")
    if name(chosen) not in calls:
        raise ValueError("unknown review label")
    entries = ", ".join(f'⟨"{k}", {v}⟩' for k, (_, v) in calls.items())
    side = "first" if chosen == first[1][1] else "second"
    result = f"""import Author
open SquareKit SquareKit.ContextualPacket SquareKit.IndependentPacket
open SquareKit.DependentPairTypedClient SquareKit.DependentPairTheoryTransport

def plan : Plan :=
  ⟨"{name(key)}", {code}, {entries}⟩
"""
    for label, (line, arg) in calls.items():
        instantiated = code.replace("(.var m)", arg)
        print(f"line {line} {label} {x} := {arg}, {p} := value in B({instantiated})")
        print(f"  goal snd(pack({instantiated}, value)) in B(fst(pack({instantiated}, value)))")
    print(f"review {side} {chosen}, free payload at slot 0, index outside")
    match rest:
        case []:
            print(f"missing proof for {key}")
            return result + "\ndef pending (s : Side) := plan.openCall s\n", False
        case [(_, ["solve", ref, ["native", term]])] if ref == key:
            proof = index(term, x)
            return result + f"\ndef answer := share plan .{side} (native {proof})\n", True
        case _:
            raise ValueError(f"expected one native proof for {key}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--revision")
    args = parser.parse_args()
    try:
        raw = args.source.read_bytes()
        digest = hashlib.sha256(raw).hexdigest()
        print("revision", digest)
        if args.revision is not None and digest != args.revision:
            raise ValueError("stale revision")
        source, closed = read(raw)
        with args.output.open("x") as f:
            f.write(source)
        print("generated, requires Lean checking")
        sys.exit(0 if closed else 2)
    except (ValueError, OSError) as exc:
        sys.exit(str(exc))
