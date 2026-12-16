"""Offer explicit arguments for an author proof, with optional exact reference."""
import argparse
from pathlib import Path
import re
import subprocess
import sys
from time import perf_counter

import forms


def run(out, label, *args, cwd=None):
    start = perf_counter()
    log = out / (label + ".log")
    with log.open("w") as stream:
        result = subprocess.run(["lean", "-j1", "-EhasSorry", *args], cwd=cwd or Path(__file__).resolve().parent,
                                stdout=stream, stderr=subprocess.STDOUT)
    print(f"{label} {perf_counter() - start:.3f}s")
    if result.returncode:
        lines = log.read_text().splitlines()
        first = next((i for i, s in enumerate(lines) if "error" in s), max(0, len(lines)-5))
        raise ValueError(f"{label} failed, see {log}\n" + "\n".join(lines[first:first+7]))
    return log.read_text()


def project(out, name, lean, module="Project"):
    root = out / name
    root.mkdir()
    (root / f"{module}.lean").write_bytes(lean)
    run(out, name, "-o", f"{module}.olean", f"{module}.lean", cwd=root)
    return root


def allowed(term):
    if isinstance(term, str):
        return term != "guess"
    match term:
        case ["fn", params, body]:
            return not forms.mentions("guess", params) and allowed(body)
        case ["all", *_]:
            return not forms.mentions("guess", term)
        case [head, *args]:
            return allowed(head) and all(x == "guess" or allowed(x) for x in args)
        case _:
            return False


def validate(raw):
    for line, form in forms.forms(raw.decode()):
        if forms.mentions("guess", form):
            if (len(form) != 5 or form[0] != "prove" or forms.mentions("guess", form[:4])
                    or not allowed(form[4])):
                name = form[1] if len(form) > 1 else "input"
                raise ValueError(f"line {line}: {name} expects guess only in proof arguments")


def expand(raw, out, module="Project"):
    validate(raw)
    draft = out / "draft.forms"
    draft.write_bytes(raw)
    marker = "_root_.SquareKit.Author.«guess»".encode()
    lean = forms.translate(b"(use guess)\n" + raw)
    lean = lean.replace(b"#check @" + marker + b"\n", b"").replace(marker, b"_")
    root = project(out, "proposal", lean)
    fills = run(out, "arguments", "--run", "Suggest.lean", draft, root).splitlines()
    if len(fills) != len(re.findall(r"\bguess\b", raw.decode())):
        raise ValueError("wrong argument count")
    holes = iter(fills)
    explicit = re.sub(r"\bguess\b", lambda _: next(holes), raw.decode()).encode()
    full = out / "expanded.forms"
    full.write_bytes(explicit)
    ordinary = project(out, "ordinary", forms.translate(explicit), module)
    return draft, full, root, ordinary, fills


def offer(raw, out, refs):
    draft, full, root, ordinary, fills = expand(raw, out)
    for module in (root, ordinary):
        run(out, module.name + "-check", "--run", "Inspect.lean", draft, full, module, *refs)
    print(f"accepted {len(fills)} arguments in {full}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--reference", type=Path)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir()
    refs = []
    if args.reference:
        reference = out / "reference.forms"
        reference.write_bytes(args.reference.read_bytes())
        refs.append(reference)
    offer(args.input.read_bytes(), out, refs)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, RecursionError) as error:
        sys.exit(str(error))
