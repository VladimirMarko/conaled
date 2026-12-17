"""Request at most two nested proofs in a selected outer application."""
import argparse
import hashlib
import json
import re
from pathlib import Path
import subprocess
import sys
import tempfile

import goals
import lookup


def allowed(names, requested):
    if requested is None:
        return names
    if requested not in names:
        raise ValueError(f"unselected head {requested}")
    return [requested]


def qualify(names):
    return "[" + ",".join("SquareKit.Author." + n for n in names) + "]"


def query(args, root):
    raw = args.source.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    if args.revision is not None and args.revision != digest:
        raise ValueError("stale revision")
    text = raw.decode()
    sites, providers = goals.parse(text)
    label = "?" + args.site
    names = [p for p in providers if p in lookup.HEADS]
    roots = allowed(names, args.root)
    children = allowed(names, args.child)
    lookup.query(raw, label, "inspect", root)
    print("roots", *roots, "children", *children)
    path = root / "Draft.lean"
    token = f'show_context "{label}"'
    original = path.read_text()
    if original.count(token) != 1:
        raise ValueError("ambiguous selection")
    tactic = f"chain_now {args.limit} {qualify(roots)} {qualify(children)}"
    if args.pool or args.apply is not None:
        if args.apply is not None and not re.fullmatch(r"[A-Za-z][A-Za-z0-9]*", args.apply):
            raise ValueError("invalid local name")
        tactic = tactic.replace("chain_now ", "pool_now ", 1)
        tactic += " " + json.dumps(args.apply or "") + " " + qualify(providers)
    path.write_text("import Chains\n" + original.replace(token, tactic))
    job = subprocess.run(["lean", "-j1", "--json", path], capture_output=True, text=True)
    rows = [json.loads(line) for line in job.stdout.splitlines()]
    errors = [m["data"] for m in rows if m["severity"] == "error"]
    expected = ["open"] + ["open goal " + n for n in sites if n != label]
    result = [json.loads(r["data"][7:]) for r in rows if r["data"].startswith("CHAINS ")]
    sources = [r["data"].split() for r in rows if r["data"].startswith("HEAD ")]
    keys = ["SquareKit.Author." + n for n in dict.fromkeys(roots + children)]
    if (job.returncode != 1 or sorted(errors) != sorted(expected) or len(result) != 1
            or [k for _, k, _ in sources] != keys):
        raise ValueError("interrupted query " + str(errors) + job.stderr)
    for _, key, owner in sources:
        print("use", providers.index(key.split(".")[-1]) + 1, key, owner)
    report = result[0]
    label = "probes" if args.pool or args.apply is not None else "locals"
    print("heads", report["heads"], label, report["locals"], "checks", report["checks"],
          "limit", args.limit, "cut" if report["cut"] else "finished")
    if args.pool or args.apply is not None:
        print("visits", report["visits"], "trials", report["trials"], "duplicates", report["repeated"])
        if args.detail:
            for choice in report["choices"]:
                print("choice", choice)
    for term in report["terms"]:
        print("term", term)
    print(len(report["stops"]), "dead ends, local misses or unsupported arguments")
    if args.detail:
        for stop in report["stops"]:
            print(stop.replace("SquareKit.Author.", "").replace("user_", ""))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("site")
    parser.add_argument("--revision")
    parser.add_argument("--root")
    parser.add_argument("--child")
    parser.add_argument("--pool", action="store_true")
    parser.add_argument("--apply", metavar="LOCAL")
    parser.add_argument("--detail", action="store_true")
    parser.add_argument("--limit", type=int, default=1024)
    try:
        args = parser.parse_args()
    except SystemExit as status:
        sys.exit(1 if status.code else 0)
    try:
        if not 0 <= args.limit <= 4096:
            raise ValueError("limit must be between 0 and 4096")
        with tempfile.TemporaryDirectory() as folder:
            query(args, Path(folder))
    except (ValueError, OSError, RecursionError) as e:
        sys.exit(str(e))
    sys.exit(2)
