"""Inspect a proof draft or propose one fill. Run in the prepared support environment."""
import argparse
import contextlib
import hashlib
import io
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import assist
import forms


def proof_sites(expr):
    match expr:
        case str():
            return [expr] if expr.startswith("?") else []
        case ["fn", _, body]:
            return proof_sites(body)
        case ["all", *_]:
            return []
        case [_, *args]:
            return [site for arg in args for site in proof_sites(arg)]
        case _:
            return []


def parse(text):
    entries = list(forms.forms(text, word=r"\??[a-zA-Z][a-zA-Z0-9]*"))
    allowed = []
    providers = []
    started = False
    for _, entry in entries:
        match entry:
            case ["prove", _, _, _, body]:
                allowed.extend(proof_sites(body))
            case ["use", *names]:
                if started:
                    raise ValueError("put imports first for a shared provider scope")
                providers.extend(names)
                continue
        started = True
    sites = {}
    for match in re.finditer(r"\?\w+", text):
        label = match[0]
        if label in sites:
            raise ValueError(f"duplicate {label}")
        sites[label] = match.span()
    if list(sites) != allowed:
        raise ValueError("use ?name only in proof bodies as a goal or argument")
    if any(c.isspace() and c not in " \t\n" for c in text):
        raise ValueError("use spaces, tabs and LF only")
    return sites, providers


def guesses(text):
    return re.finditer(r"(?<!\?)\bguess\b", text)


def location(text, start):
    prefix = text[:start].split("\n")
    return f"{len(prefix)}:{len(prefix[-1])+1}"


def contexts(text, sites, root):
    prefix = "OpenSite"
    while prefix in text:
        prefix += "Z"
    names = {label: prefix + label[1:] for label in sites}
    source = re.sub(r"\?\w+", lambda m: names[m[0]], text).encode()
    assist.validate(source)
    imports = [*names.values(), "guess"]
    lean = forms.translate(("(use " + " ".join(imports) + ")\n").encode() + source).decode()
    for name in imports:
        marker = f"_root_.SquareKit.Author.«{name}»"
        value = "_" if name == "guess" else f'(by show_context "?{name[len(prefix):]}")'
        lean = lean.replace(f"#check @{marker}\n", "").replace(marker, value)
    path = root / "Draft.lean"
    path.write_text("import InspectGoal\n" + lean)
    result = subprocess.run(["lean", "-j1", "--json", path], capture_output=True, text=True)
    rows = {}
    errors = []
    for line in result.stdout.splitlines():
        item = json.loads(line)
        data = item["data"]
        if item["severity"] == "error":
            errors.append(data)
        elif data.startswith("CONTEXT "):
            row = json.loads(data.removeprefix("CONTEXT "))
            if row["site"] in rows:
                raise ValueError("duplicate diagnostic")
            rows[row["site"]] = row
    expected = ["open goal " + label for label in sites]
    if result.returncode != 1 or sorted(errors) != sorted(expected) or rows.keys() != sites.keys():
        raise ValueError("blocked draft\n" + "\n".join(errors) + result.stderr)
    return rows


def probe(text, sites, root, *, selected=None):
    rows = contexts(text, sites, root)
    for label, (start, _) in sites.items():
        if selected is not None and label != selected:
            continue
        row = rows[label]
        context = row["context"]
        print(location(text, start), label, "goal", row["goal"].replace("user_", ""))
        print("locals", ", ".join(f"{n} : {t}" for n, (t, _) in context).replace("user_", ""))
        print("matches", *(n.removeprefix("user_") for n, (_, ok) in context if ok))


def compare(pattern, actual, path="file"):
    if isinstance(pattern, str) and pattern.startswith("?"):
        print("unprotected", pattern, "at", path)
        return
    if isinstance(pattern, list) and isinstance(actual, list) and len(pattern) == len(actual):
        for index, (x, y) in enumerate(zip(pattern, actual)):
            compare(x, y, f"{path}/{index}")
    elif pattern != actual:
        raise ValueError(f"intent mismatch at {path}, expected {pattern}, found {actual}")


def check_pin(path, text):
    reference = path.read_bytes().decode()
    parse(reference)
    expected = [e for _, e in forms.forms(reference, word=r"\??[a-zA-Z][a-zA-Z0-9]*")]
    compare(expected, [e for _, e in forms.forms(text)])
    print("intent matched outside unprotected sites")


def run(args, root):
    original = args.source.read_bytes()
    text = original.decode()
    sites, providers = parse(text)
    if args.edit:
        if len(args.edit) != 4:
            raise ValueError("expected REVISION LABEL TERM NEWFILE")
        revision, label, term, filename = args.edit
        if hashlib.sha256(text.encode()).hexdigest() != revision:
            raise ValueError("stale source revision")
        key = "?" + label
        if key not in sites:
            raise ValueError(f"no such goal {key}")
        start, end = sites[key]
        print("trying", key, "at", location(text, start), term)
        [(line, parsed)] = forms.forms("(use " + term + ")")
        if len(parsed) != 2 or parsed[0] != "use" or forms.mentions("guess", parsed):
            raise ValueError("expected one explicit term")
        text = text[:start] + term + text[end:]
        sites, providers = parse(text)
    print("revision", hashlib.sha256(text.encode()).hexdigest())
    print("SquareKit.Author", *providers)
    if sites:
        if args.pin:
            raise ValueError("intent check requires all goals filled")
        probe(text, sites, root)
        for match in guesses(text):
            print(location(text, match.start()), "guess pending ordinary expansion")
        print("open draft, matches by local type conversion only")
    else:
        with contextlib.redirect_stdout(io.StringIO()):
            assist.offer(text.encode(), root, [])
        text = (root / "expanded.forms").read_bytes().decode()
        print("checked ordinary source")
        for value in (root / "arguments.log").read_text().splitlines():
            print("guess =>", value)
        if args.pin:
            check_pin(args.pin, text)
    if args.edit:
        if args.source.read_bytes() != original:
            raise ValueError("stale source revision")
        with Path(filename).open("xb") as out:
            out.write(text.encode())
        print("written revision", hashlib.sha256(text.encode()).hexdigest())
    return 2 if sites else 0


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pin", type=Path, help="reviewed explicit file with optional unprotected ?sites")
    parser.add_argument("source", type=Path)
    parser.add_argument("edit", nargs="*", metavar="REVISION LABEL TERM NEWFILE")
    try:
        args = parser.parse_args()
    except SystemExit as status:
        sys.exit(1 if status.code else 0)
    tmp = ""
    try:
        with tempfile.TemporaryDirectory() as tmp:
            sys.exit(run(args, Path(tmp)))
    except (ValueError, OSError, RecursionError) as err:
        sys.stdout.flush()
        print(str(err).replace(tmp, "<scratch>") if tmp else err, file=sys.stderr)
        sys.exit(1)
