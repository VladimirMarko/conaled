from dataclasses import dataclass, field, replace
from nested import trace, keys

@dataclass(frozen=True)
class Span:
    start: tuple
    end: tuple

    def __contains__(self, point):
        return self.start <= point < self.end

    def place(self, target, point):
        line, col = point
        if line == self.start[0]:
            col += target.start[1] - self.start[1]
        return line + target.start[0] - self.start[0], col

@dataclass
class Snapshot:
    sites: dict
    env: dict
    records: dict
    checked: list = field(default_factory=list)

    def get(self, point):
        return self.records[point]

    def write(self, cell, value):
        env = {**self.env, cell: value}
        records = self.records.copy()
        checked = []
        for point, (path, name) in self.sites.items():
            if cell in keys(path, name, self.get(point)):
                checked.append(point)
                records[point] = trace(path, name, env)
        return Snapshot(self.sites, env, records, checked)

@dataclass
class Move:
    index: Snapshot
    anchors: dict
    searches: dict
    source: Span
    target: Span

    def write(self, cell, value):
        return replace(self, index=self.index.write(cell, value))

    def diagnostic(self, old, here):
        point = self.anchors[here]
        first = old.get(point)
        last = self.index.get(here)
        before = old.sites[point][0]
        after = self.index.sites[here][0]
        binder = None if last[-1] == "stop" else last[-1]
        return {
            "from": point,
            "to": here,
            "old": None if first[-1] == "stop" else first[-1],
            "new": binder,
            "unresolved": binder is None,
            "binder_at": self.source.place(self.target, binder)
                         if binder is not None and binder in self.source else binder,
            "before": list(zip(before, first)),
            "after": list(zip(after, last)),
        }

def transplant(old, source, target):
    """Project a supplied verbatim subtree onto a disjoint expression site."""
    if source.start < target.end and target.start < source.end:
        raise ValueError("overlapping subtrees")
    first = next((path for point, (path, _) in old.sites.items() if point in target), None)
    if first is None:
        raise ValueError("empty target")
    outside = tuple(f for f in first if f not in target)
    sites, records, anchors, searches = {}, {}, {}, {}
    for point, (path, name) in old.sites.items():
        if point not in source:
            continue
        inner = tuple(f for f in path if f in source)
        here = source.place(target, point)
        anchors[here] = point
        sites[here] = inner + outside, name
        record = old.get(point)
        if len(record) > len(inner):
            if name not in searches:
                searches[name] = trace(outside, name, old.env)
            record = (None,) * len(inner) + searches[name]
        records[here] = record
    if not sites:
        raise ValueError("empty source")
    return Move(Snapshot(sites, old.env, records), anchors, searches, source, target)

def transfer():
    from nested import Index, read

    old = Index(*read("transfer"))
    graft = transplant(old, Span((7, 17), (7, 56)), Span((8, 17), (8, 56)))
    lost = graft.write(((8, 11), "x"), None)
    return [dict(lost.diagnostic(old, point), name=name,
                 moved=graft.diagnostic(old, point)["new"],
                 rechecked=point in lost.index.checked)
            for point, (_, name) in lost.index.sites.items()]

if __name__ == "__main__":
    import json

    for event in transfer():
        print(json.dumps(event))
