"""Read-only proof search. Every successful query leaves the source open."""
import argparse
import contextlib
import hashlib
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile

import goals

HEADS = ("same", "along", "pair", "branches", "entry", "enclose",
         "symmetry", "congruence2", "associativity", "branching", "multiplicative")


def query(raw, label, mode, root):
    text = raw.decode()
    sites, providers = goals.parse(text)
    if label not in sites:
        raise ValueError("unknown proof slot")
    print("revision", hashlib.sha256(raw).hexdigest())
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        goals.probe(text, sites, root)
    lines = buf.getvalue().splitlines()
    # Local types can wrap onto a line beginning with any user identifier.
    headers = [f"{goals.location(text, start)} {name} goal " for name, (start, _) in sites.items()]
    index = list(sites).index(label)
    start = next(i for i, line in enumerate(lines) if line.startswith(headers[index]))
    stop = len(lines)
    if index + 1 < len(headers):
        stop = next(i for i, line in enumerate(lines) if line.startswith(headers[index + 1]))
    print(*lines[start:stop], sep="\n")
    print("selected", *providers)
    print("guess count", sum(1 for _ in goals.guesses(text)))
    if mode == "inspect":
        return
    path = root / "Draft.lean"
    source = path.read_text()
    token = f'show_context "{label}"'
    if source.count(token) != 1:
        raise ValueError("unmapped selection")
    chosen = [p for p in providers if p in HEADS]
    if mode == "bounded" and not chosen:
        print("no selected search heads")
        return
    names = ["SquareKit.Author." + p for p in chosen]
    tactic = {"bounded": "lookup_now " + " ".join(names),
              "native": "exact?", "all": "apply? +all"}[mode]
    path.write_text("import FindApps\n" + source.replace(token, tactic))
    proc = subprocess.run(["lean", "-j1", "--json", path], capture_output=True, text=True)
    data = [json.loads(line) for line in proc.stdout.splitlines()]
    if mode != "bounded":
        if proc.returncode not in (0, 1) or not data:
            raise ValueError("native lookup failed " + proc.stderr)
        if not any(m["data"].startswith("Try ") for m in data):
            print("no native suggestion reported")
        for msg in data:
            if msg["severity"] == "error" or msg["data"].startswith("Try "):
                print(msg["data"])
        return
    errors = [m["data"] for m in data if m["severity"] == "error"]
    expected = ["open"] + ["open goal " + site for site in sites if site != label]
    rows = [json.loads(m["data"][7:]) for m in data if m["data"].startswith("LOOKUP ")]
    if (proc.returncode != 1 or sorted(errors) != sorted(expected)
            or [r["head"] for r in rows] != names):
        raise ValueError("search failed " + str(errors) + proc.stderr)
    for name, row in zip(chosen, rows):
        hits = row["hits"]
        print("use", providers.index(name)+1, row["head"], "from", row["module"],
              "local checks", hits["checks"], "cut" if hits["cut"] else "finished")
        for args in hits["applications"]:
            print(f"  ({name} {args.replace('user_', '')})")
        for miss in hits["misses"]:
            print("  blocked", miss.replace("user_", "").replace("SquareKit.Author.", ""))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("label")
    parser.add_argument("--revision")
    parser.add_argument("--mode", choices=["inspect", "bounded", "native", "all"], default="bounded")
    try:
        args = parser.parse_args()
    except SystemExit as status:
        sys.exit(1 if status.code else 0)
    try:
        with tempfile.TemporaryDirectory() as temp:
            raw = args.source.read_bytes()
            if args.revision is not None and args.revision != hashlib.sha256(raw).hexdigest():
                raise ValueError("stale source revision")
            query(raw, "?" + args.label, args.mode, Path(temp))
    except (ValueError, OSError) as e:
        sys.exit(str(e))
    sys.exit(2)
