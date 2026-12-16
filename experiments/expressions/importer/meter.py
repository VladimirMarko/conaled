"""Compare additional dependency capture over the same provider generation."""
from dataclasses import dataclass


@dataclass(frozen=True)
class Snapshot:
    table: tuple
    slots: tuple


def snapshot(base, shadow, names, table):
    # Fixed, single writer. Read once into immutable bytes before publishing.
    # The first eight slots are olean locations, the next eight are sources.
    raw = []
    for suffix in (".olean", ".lean"):
        for folder in (shadow, base):
            for name in names:
                try:
                    data = (folder / (name + suffix)).read_bytes()
                except FileNotFoundError:
                    data = None
                raw.append(data)
    entries = tuple((early, tuple(deps)) for early, deps in table)
    for i, (early, _) in enumerate(entries):
        if early != (raw[i] is not None):
            raise ValueError("disagreeing roots")
        j = i if early else i + len(names)
        if raw[j] is None or raw[j + 2 * len(names)] is None:
            raise ValueError("missing selected artifact or source")
    return Snapshot(entries, tuple(raw))


def closure(snapshot, i):
    keys, done = [], set()
    n = len(snapshot.table)

    def visit(j):
        if j in done:
            return
        early, deps = snapshot.table[j]
        keys.append(j)
        if not early:
            keys.append(j + n)
        keys.append(j + (2 if early else 3) * n)
        for k in deps:
            if k >= j:
                raise ValueError("rank")
            visit(k)
        done.add(j)

    visit(i)
    return keys


def retain(snapshot, keys):
    return tuple((k, snapshot.slots[k]) for k in keys)


def work(records):
    return (len(records), sum(data is None for _, data in records),
            sum(len(data) for _, data in records if data is not None))


def measure(label, snapshot, trace):
    root = len(snapshot.table) - 1
    whole = retain(snapshot, range(len(snapshot.slots)))
    joined = retain(snapshot, closure(snapshot, root))
    if [k for k, _ in joined if k < 2 * len(snapshot.table)] != trace:
        raise ValueError("inconsistent probes")
    separate = [retain(snapshot, closure(snapshot, i)) for i in range(root + 1)]
    rows = tuple(p for row in separate for p in row)
    print(label, "full", work(whole), "ordered", work(joined),
          "per-module", work(rows), "retained keys", len(set(k for k, _ in rows)),
          "fanout", [len(r) for r in separate], flush=True)
    return joined


def compare(receipt, now):
    observed = []
    for key, old in receipt:
        new = now.slots[key]
        observed.append((key, new))
        if old != new:
            return False, work(observed)
    return True, work(observed)


def read_keys(base, shadow, names, keys):
    ids = [(folder, name + suffix) for suffix in (".olean", ".lean")
           for folder in (shadow, base) for name in names]
    rows = []
    for i in keys:
        folder, name = ids[i]
        try:
            payload = (folder / name).read_bytes()
        except FileNotFoundError:
            payload = None
        rows.append((i, payload))
    return tuple(rows)


def sample(base, shadow, names, data):
    # Marginal cost once the module graph is available, with warm files.
    from time import perf_counter_ns
    n = len(names)
    keys = {"full": list(range(4*n)),
            "ordered": closure(data, n-1),
            "per-module": [k for i in range(n) for k in closure(data, i)]}
    for strategy, plan in keys.items():
        expected = retain(data, plan)
        start = perf_counter_ns()
        for _ in range(100):
            if read_keys(base, shadow, names, plan) != expected:
                raise ValueError("generation changed")
        print(strategy, "100 warm checks ns", perf_counter_ns() - start)
