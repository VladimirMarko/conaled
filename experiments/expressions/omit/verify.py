"""Compare an authored call with the proposed draft before invoking Lean."""
import re

import forms


def located(text):
    positions = iter(f"{i}:{m.start()+1}" for i, line in enumerate(text.splitlines(), 1)
                     for m in re.finditer(r"\(", line))
    where = {}

    def mark(t):
        if isinstance(t, list):
            where[id(t)] = next(positions)
            for x in t:
                mark(x)

    entries = [entry for _, entry in forms.forms(text)]
    for entry in entries:
        mark(entry)
    return entries, where


def check(source, draft):
    original, where = located(source)
    proposed = iter(t for _, t in forms.forms(draft))
    patterns = {}
    visible = set()

    sites = {}
    issued = []

    def follow(t, result, path, key):
        if isinstance(t, list) and t[:1] in (["via"], ["pos"]):
            if key[1:2] != (4,) or issued[key[0]][0] != "prove":
                raise ValueError(f"{where[id(t)]} pattern outside proof")
            if len(t) < 2 or not isinstance(t[1], str) or t[1] not in patterns:
                raise ValueError(f"{where[id(t)]} unknown pattern {t[1:2]}")
            target, roles = patterns[t[1]]
            site = f"{where[id(t)]} {t[1]}"
            required = [r for r in roles if r != "guess"]
            args = t[2:] if t[0] == "via" else [[r, v] for r, v in zip(required, t[2:])]
            if len(t[2:]) != len(required):
                raise ValueError(f"{site} expected roles {' '.join(required)}")
            if (not all(isinstance(a, list) and len(a) == 2 for a in args)
                    or [a[0] for a in args] != required):
                raise ValueError(f"{site} expected roles {' '.join(required)}")
            explicit = dict(args)
            if not isinstance(result, list) or len(result) != len(roles)+1 or result[0] != target:
                raise ValueError(f"{site} expected application of {target}")
            for n, role in enumerate(roles, 1):
                if role != "guess" and explicit[role] == "guess":
                    raise ValueError(f"{site} argument {n} needs explicit {role}")
                slot = key + (n,)
                sites[slot] = f"{site} argument {n} ({role})"
                follow("guess" if role == "guess" else explicit[role], result[n], sites[slot], slot)
        elif isinstance(t, list) and isinstance(result, list) and len(t) == len(result):
            if t[:1] in (["fn"], ["all"]) and len(t) == 3:
                if t[:2] != result[:2] or (t[0] == "all" and t != result):
                    raise ValueError(f"{where[id(t)]} changed binder or type")
                if t[0] == "fn":
                    follow(t[2], result[2], path, key + (2,))
                return
            for i, (x, y) in enumerate(zip(t, result)):
                slot = key + (i,)
                if x == "guess" and i and key[1:2] == (4,) and issued[key[0]][0] == "prove":
                    name = t[0] if isinstance(t[0], str) else "application"
                    sites[slot] = f"{where[id(t)]} {name} argument {i} (guess)"
                follow(x, y, path, slot)
        elif t != result:
            raise ValueError(f"{path} got {result}, restore {t}")

    for entry in original:
        if entry[:1] == ["omit"]:
            if len(entry) < 4 or not all(isinstance(x, str) for x in entry):
                raise ValueError(f"{where[id(entry)]} malformed pattern")
            if entry[1] in patterns:
                raise ValueError(f"{where[id(entry)]} duplicate pattern {entry[1]}")
            if entry[2] not in visible:
                raise ValueError(f"{where[id(entry)]} unknown global {entry[2]}")
            seen = set()
            for name in entry[3:]:
                if name != "guess" and name in seen:
                    raise ValueError(f"{where[id(entry)]} duplicate role {name}")
                seen.add(name)
            patterns[entry[1]] = entry[2], entry[3:]
        else:
            names = entry[1:] if entry[:1] == ["use"] else entry[1:2]
            if not names or not all(isinstance(x, str) for x in names):
                raise ValueError(f"{where[id(entry)]} malformed declaration")
            issued.append(entry)
            result = next(proposed, None)
            follow(entry, result, where[id(entry)], (len(issued)-1,))
            for marker in ("via", "pos"):
                if forms.mentions(marker, result):
                    raise ValueError(f"{where[id(entry)]} reserved {marker}")
            visible.update(names)
    if next(proposed, None) is not None:
        raise ValueError("unexpected declaration")
    return sites
