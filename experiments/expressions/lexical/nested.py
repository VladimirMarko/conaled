"""Inspect relative and physical binding reads on two fixed Forms sources."""
from pathlib import Path
from hashlib import sha256
import re
import sys

root = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(root / 'scripts'))
from forms import forms, translate


def read(project="enclosure"):
    raw = {"enclosure": root / "experiments/expressions/enclosure.forms",
           "transfer": Path(__file__).with_name("transfer.forms")}[project].read_bytes()
    expected = {
        "enclosure": "3ca01bd44ac4746064e4f0882fc39f2ea56b28e2cbd1c4697f413e89a88bb553",
        "transfer": "f59cafe46a642a276f46b12d19690a1cf9a656268636398e4c77ed887cc75896",
    }
    if sha256(raw).hexdigest() != expected[project]:
        raise ValueError("unexpected source")

    translate(raw)
    text = raw.decode()
    stream = iter((m.group(), (no, m.start()+1)) for no, line in enumerate(text.splitlines(), 1)
                  for m in re.finditer(r"[^()\s]+", line))
    sites = {}
    env = {}
    outer = ((0, 0),)

    def point(word):
        token, loc = next(stream)
        if word != token:
            raise ValueError(word)
        return loc

    def bind(params, path):
        for name, ty in params:
            key = point(name)
            walk(ty, path)
            env[key, name] = key
            path = (key,) + path
        return path

    def walk(expr, path):
        if isinstance(expr, str):
            sites[point(expr)] = (path, expr)
        elif expr[0] in ("all", "fn"):
            point(expr[0])
            walk(expr[2], bind(expr[1], path))
        else:
            for item in expr:
                walk(item, path)

    for _, entry in forms(text):
        tag = entry[0]
        point(tag)
        if tag == "use":
            for name in entry[1:]:
                env[(0, 0), name] = point(name)
        else:
            _, name, params, ty, body = entry
            key = point(name)
            path = bind(params, outer)
            walk(ty, path)
            if body == "compute":
                point(body)
            else:
                walk(body, path)
            env[key, name] = key
            outer = (key,) + outer
    if next(stream, None) is not None:
        raise ValueError("trailing token")
    return sites, env


def keys(path, name, record):
    return [(frame, name) for frame in path[:len(record)]]


def trace(path, name, env):
    rows = []
    for frame in path:
        found = env.get((frame, name))
        rows.append(found)
        if found is not None:
            return tuple(rows)
    return (*rows, "stop")


class Index:
    def __init__(self, sites, env, previous=None, edit=None, suffix=False):
        if previous is None:
            parents = {}
            for path, _ in sites.values():
                if len(set(path)) != len(path):
                    raise ValueError("cycle")
                for item, parent in zip(path, (*path[1:], None)):
                    if parents.setdefault(item, parent) != parent:
                        raise ValueError("multiple parents")
        self.sites = sites
        self.env = env
        self.pool = {}
        self.links = {}
        self.changed = []
        for path, name in (previous.links if previous else dict.fromkeys(sites.values())):
            if previous:
                record = previous.links[path, name]
                if edit not in keys(path, name, record):
                    self.pool[name, record] = record
                    self.links[path, name] = record
                    continue
            self.changed.append((path, name))
        self.runs = 0
        checked = {}
        tail = None
        for path, name in self.changed:
            group = path.index(edit[0]) if previous else None
            if group is not None and group in checked:
                self.links[path, name] = checked[group]
                continue
            if suffix and previous:
                if tail is None:
                    tail = trace(path[group:], name, env)
                    self.runs += 1
                record = (None,) * group + tail
            else:
                record = trace(path, name, env)
                self.runs += 1
            self.links[path, name] = self.pool.setdefault((name, record), record)
            if group is not None:
                checked[group] = self.links[path, name]

    def get(self, site):
        return self.links[self.sites[site]]

    def write(self, cell, value, suffix=False):
        return Index(self.sites, {**self.env, cell: value}, self, cell, suffix)

    def diagnostic(self, previous, site):
        """Report a fixed occurrence relative to the immediately preceding version."""
        path, name = self.sites[site]
        record = self.get(site)
        return {
            "at": site,
            "name": name,
            "answer": None if record[-1] == "stop" else record[-1],
            "reads": list(zip(path, record)),
            "rechecked": (path, name) in self.changed,
            "answer_changed": record[-1] != previous.get(site)[-1],
            "different": record != previous.get(site),
        }


if __name__ == "__main__":
    import json

    original = Index(*read("transfer"))
    removed = original.write(((8, 11), "x"), None, suffix=True)
    for loc, (_, word) in original.sites.items():
        if word == "x" and loc[0] in (7, 8):
            print(json.dumps(removed.diagnostic(original, loc)))
