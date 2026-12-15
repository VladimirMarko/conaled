"""Expand author-selected arguments to an ordinary guess draft."""
import argparse
import re
from pathlib import Path
import sys

import forms
import assist
from verify import check, located


def show(t):
    return t if isinstance(t, str) else "(" + " ".join(map(show, t)) + ")"


def draft(source):
    table = {}
    entries, where = located(source)

    def expand(t):
        match t:
            case [("via" | "pos") as mode, name, *args]:
                if not isinstance(name, str) or name not in table:
                    raise ValueError(f"{where[id(t)]} unknown pattern {name}")
                head, slots = table[name]
                labels = [s for s in slots if s != "guess"]
                if mode == "pos":
                    args = [[None, x] for x in args]
                if len(labels) != len(args) or any(not isinstance(x, list) or len(x) != 2 for x in args):
                    raise ValueError(f"{where[id(t)]} {name} expected roles {' '.join(labels)}")
                values = iter(args)
                return [head, *("guess" if s == "guess" else expand(next(values)[1]) for s in slots)]
            case list():
                return list(map(expand, t))
            case _:
                return t

    for entry in entries:
        match entry:
            case ["omit", name, head, *slots]:
                if not slots or not all(isinstance(x, str) for x in entry):
                    raise ValueError(f"{where[id(entry)]} malformed pattern")
                table[name] = head, slots
            case ["prove", name, params, ty, body]:
                yield ["prove", name, params, ty, expand(body)]
            case _:
                yield entry


def differences(sites, chosen, expected):
    def entries(path):
        return [t for _, t in forms.forms(path.read_text())]

    def at(t, key):
        for i in key:
            if not isinstance(t, list) or len(t) <= i:
                return None
            t = t[i]
        return t

    aligned = {}

    def normalize(t, source, dest, track):
        # Preserve source locations while assigning each argument its position
        # in the ordinary reader's left-associated application.
        if track and source in sites:
            aligned[dest] = sites[source]
        if not isinstance(t, list):
            return t
        if t[:1] in (["fn"], ["all"]):
            head, params, body = t
            return [head, [[n, normalize(ty, (), (), False)] for n, ty in params],
                    normalize(body, source + (2,), dest + (2,), track)]
        spine = []
        while isinstance(t, list) and t[:1] not in (["fn"], ["all"]):
            spine.append((source, t[1:]))
            source += (0,)
            t = t[0]
        result = [normalize(t, source, dest + (0,), track)]
        for prefix, args in reversed(spine):
            for i, arg in enumerate(args, 1):
                result.append(normalize(arg, prefix + (i,), dest + (len(result),), track))
        return result

    def bodies(path, track):
        data = entries(path)
        for i, entry in enumerate(data):
            if entry[0] == "prove":
                entry[4] = normalize(entry[4], (i, 4), (i, 4), track)
        return data

    actual, wanted = bodies(chosen, True), bodies(expected, False)
    messages = []
    for key, site in aligned.items():
        a, b = at(actual, key), at(wanted, key)
        if a is None or b is None or a == b:
            continue
        if (isinstance(a, list) and isinstance(b, list) and len(a) == len(b)
                and all(key + (i,) in aligned or x == y
                        for i, (x, y) in enumerate(zip(a, b)))):
            continue
        messages.append(f"{site} selected {show(a)}, restore {show(b)} with an explicit application")
    return "\n".join(messages)


def missing(out, sites):
    """Match an elaborator placeholder position to the same ordered source slot."""
    log = (out / "proposal.log").read_text()
    loc = re.search(r"Project.lean:(\d+):(\d+): error: .*synthesize placeholder", log)
    if not loc:
        return None
    holes = [site for site in sites.values() if site.endswith("(guess)")]
    project = (out / "proposal/Project.lean").read_text()
    places = [(i, m.start()) for i, line in enumerate(project.splitlines(), 1)
              for m in re.finditer(r"(?<!\w)_(?!\w)", line)]
    position = tuple(map(int, loc.groups()))
    if len(places) == len(holes) and position in places:
        return holes[places.index(position)]
    return "see generated Lean location"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--check", type=Path)
    parser.add_argument("--offer", type=Path)
    parser.add_argument("--reference", type=Path)
    args = parser.parse_args()
    raw = args.input.read_text()
    result = args.check.read_text() if args.check else "".join(show(t) + "\n" for t in draft(raw))
    sites = check(raw, result)
    assist.validate(result.encode())
    forms.translate(b"(use guess)\n" + result.encode())
    if args.offer:
        out = args.offer.resolve()
        out.mkdir()
        refs = []
        if args.reference:
            ref = out / "reference.forms"
            ref.write_bytes(args.reference.read_bytes())
            refs.append(ref)
        try:
            assist.offer(result.encode(), out, refs)
        except ValueError as err:
            if str(err).startswith("proposal failed"):
                location = missing(out, sites)
                if location:
                    raise ValueError(f"unresolved {location}, supply the argument explicitly\n{err}") from err
                if "type mismatch" in str(err).lower():
                    raise ValueError(f"type error in application\n{err}") from err
            if str(err).startswith("arguments failed") and any(
                    kind in str(err) for kind in ("unsupported argument", "unavailable name", "escaping variable")):
                raise ValueError(f"cannot recover ordinary syntax, supply explicit arguments\n{err}") from err
            full = out / "expanded.forms"
            if refs and full.exists() and "reference" in str(err):
                details = differences(sites, full, ref)
                if details:
                    raise ValueError(details) from err
            raise
        return
    if args.reference:
        parser.error("--reference requires --offer")
    print(result, end="")


if __name__ == "__main__":
    try:
        main()
    except ValueError as e:
        sys.exit(str(e))
