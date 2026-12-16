"""Inspect a proof conditional on an explicit partial assignment."""
import argparse
from hashlib import sha256
from pathlib import Path
import sys
import tempfile

import assist
import batch
import goals


def checked(raw, root, refs):
    if refs:
        raise ValueError("use an explicit pin")
    draft, full, first, second, _ = assist.expand(raw, root, "Expanded")
    assist.run(root, "comparison", "--run", "PairCheck.lean", draft, full, first, second)


def run(args, root):
    if args.out:
        if not args.rows or args.start:
            raise ValueError("expected complete assignment and output")
        return batch.run(argparse.Namespace(source=args.source, submission=args.rows, out=args.out,
                                            pin=args.pin, diagnose=False, template=None), root, checked)
    if args.pin:
        raise ValueError("expected complete submission with pin")
    raw = args.source.read_bytes()
    text = raw.decode()
    sites, _ = goals.parse(text)
    if not sites:
        raise ValueError("expected proof slots")
    digest = sha256(raw).hexdigest()
    print("revision", digest)
    if args.start:
        if args.rows:
            raise ValueError("expected source only with --start")
        batch.publish(args.start, (digest + "\n").encode(), args.source, raw)
        print("open", *sites)
        return 2
    data = args.rows.read_bytes().decode() if args.rows else digest + "\n"
    given = batch.partial(data, digest, sites)
    pending = {k: v for k, v in sites.items() if k not in given}
    if not pending:
        raise ValueError("use a complete submission for checking")
    for name, term in given.items():
        print("assuming", name, "=", term)
    draft = batch.splice(text, sites, {name: given.get(name, name) for name in sites})
    labels, _ = goals.parse(draft)
    if list(labels) != list(pending):
        raise ValueError("changed pending labels")
    rows = goals.contexts(draft, labels, root)
    print("conditional inspection only")
    batch.show(text, pending, rows)
    return 2


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path)
    p.add_argument("rows", type=Path, nargs="?")
    p.add_argument("out", type=Path, nargs="?")
    p.add_argument("--pin", type=Path)
    p.add_argument("--start", type=Path)
    try:
        args = p.parse_args()
    except SystemExit as status:
        sys.exit(1 if status.code else 0)
    with tempfile.TemporaryDirectory() as scratch:
        try:
            sys.exit(run(args, Path(scratch)))
        except (ValueError, OSError, RecursionError) as error:
            sys.exit(str(error).replace(scratch, "<scratch>"))
