"""Inspect proof slots together or check a complete submission against one revision."""
import argparse
import contextlib
from hashlib import sha256
import io
import os
from pathlib import Path
import sys
import tempfile

import assist
import forms
import goals


def publish(path, data, source, raw):
    with tempfile.TemporaryDirectory(dir=path.parent) as staging:
        ready = Path(staging) / "ready"
        ready.write_bytes(data)
        if source.read_bytes() != raw:
            raise ValueError("stale source revision")
        os.link(ready, path)


def display(items):
    return ", ".join(f"{n} : {t}" for n, t in items).replace("user_", "") or "-"


def inspect(text, sites, root):
    rows = goals.contexts(text, sites, root)
    show(text, sites, rows)


def show(text, sites, rows):
    contexts = {k: [(n, t) for n, (t, _) in row["context"]] for k, row in rows.items()}
    common = []
    for group in zip(*contexts.values()):
        if not all(pair == group[0] for pair in group):
            break
        common.append(group[0])
    print("shared display", display(common))
    for k, (start, _) in sites.items():
        row = rows[k]
        print(goals.location(text, start), k, "goal", row["goal"].replace("user_", ""))
        rest = contexts[k][len(common):]
        if rest:
            print("additional", display(rest))
        print("matches", *(n.removeprefix("user_") for n, (_, ok) in row["context"] if ok))
    for match in goals.guesses(text):
        print(goals.location(text, match.start()), "guess pending")


def render(expr):
    return expr if isinstance(expr, str) else "(" + " ".join(map(render, expr)) + ")"


def partial(data, digest, sites):
    header, _, body = data.partition("\n")
    if header != digest:
        raise ValueError("stale submission")
    terms = {}
    for line, row in forms.forms("\n" + body):
        if len(row) != 2 or not isinstance(row[0], str) or forms.mentions("guess", row[1]):
            raise ValueError(f"line {line}: expected (label explicitTerm)")
        label = "?" + row[0]
        if label in terms:
            raise ValueError(f"line {line}: duplicate {label}")
        if label not in sites:
            raise ValueError(f"line {line}: unknown {label}")
        terms[label] = render(row[1])
    return terms


def read(data, digest, sites):
    terms = partial(data, digest, sites)
    missing = [s for s in sites if s not in terms]
    if missing:
        raise ValueError("missing " + " ".join(missing))
    return terms


def splice(text, sites, terms, omit=None):
    pieces = []
    last = 0
    for k, (start, end) in sites.items():
        pieces.extend([text[last:start], k if k == omit else terms[k]])
        last = end
    return "".join([*pieces, text[last:]])


def diagnose(text, sites, terms, root):
    print("single omissions that restore inspection, no attribution of blame")
    for i, key in enumerate(sites):
        path = root / str(i)
        path.mkdir()
        partial = splice(text, sites, terms, key)
        try:
            rows = goals.contexts(partial, goals.parse(partial)[0], path)
        except ValueError:
            continue
        print("reopening", key, "at", goals.location(text, sites[key][0]),
              "instead of", terms[key], "goal", rows[key]["goal"].replace("user_", ""))


def run(args, root, offer=assist.offer):
    raw = args.source.read_bytes()
    text = raw.decode()
    sites, _ = goals.parse(text)
    if not sites:
        raise ValueError("expected at least one proof slot")
    digest = sha256(raw).hexdigest()
    print("revision", digest)
    if not args.submission:
        if args.out or args.pin or args.diagnose:
            raise ValueError("expected submission and destination")
        inspect(text, sites, root)
        if args.template:
            data = digest + "\n" + "".join(f"({k[1:]})\n" for k in sites)
            publish(args.template, data.encode(), args.source, raw)
        return 2
    if not args.out or args.template:
        raise ValueError("expected submission and destination only")
    if os.path.lexists(args.out):
        raise ValueError("output exists")
    terms = read(args.submission.read_bytes().decode(), digest, sites)
    proposal = splice(text, sites, terms)
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            offer(proposal.encode(), root, [])
    except ValueError as exc:
        if args.diagnose and str(exc).startswith("proposal failed"):
            diagnose(text, sites, terms, root)
        raise ValueError("joint check: " + str(exc)) from exc
    expanded = (root / "expanded.forms").read_bytes()
    print("checked ordinary source")
    for match, term in zip(goals.guesses(text), (root / "arguments.log").read_text().splitlines(),
                           strict=True):
        print(goals.location(text, match.start()), "guess =>", term)
    if args.pin:
        goals.check_pin(args.pin, expanded.decode())
    publish(args.out, expanded, args.source, raw)
    print("written revision", sha256(expanded).hexdigest())
    return 0


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("submission", type=Path, nargs="?")
    parser.add_argument("out", type=Path, nargs="?")
    parser.add_argument("--template", type=Path)
    parser.add_argument("--pin", type=Path)
    parser.add_argument("--diagnose", action="store_true")
    try:
        args = parser.parse_args()
    except SystemExit as status:
        sys.exit(1 if status.code else 0)
    with tempfile.TemporaryDirectory() as scratch:
        try:
            sys.exit(run(args, Path(scratch)))
        except (ValueError, OSError, RecursionError) as exc:
            sys.exit(str(exc).replace(scratch, "<scratch>"))
