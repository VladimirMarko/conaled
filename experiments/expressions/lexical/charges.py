"""Logical counts for the same fixed set of source locations on each route."""
from nested import read, Index, keys, trace


def prices(sites, old, now, cell=None, keep=True):
    def fill(t):
        return 2*len(t) + 2

    def refresh(k):
        return old is None or cell in keys(*k, old.links[k])

    def scan(k):
        if old is None:
            return 0
        path, name = k
        if cell[1] != name:
            return 1
        used = keys(*k, old.links[k])
        return 2 + (used.index(cell)+1 if cell in used else len(used))

    n = len(sites)
    p = len(now.links)
    setup = 2*n if old is None else 0
    fresh = sum(fill(now.links[k]) for k in sites.values())
    grouped = setup+n+sum(fill(r) for r in now.links.values())
    point = sum(scan(k) + (fill(now.links[k]) if refresh(k) else 0) for k in sites.values())
    common = setup+n+sum(scan(k) for k in now.links)
    path = common+sum(fill(now.links[k]) for k in now.changed)
    direct, suffix = point, path
    if old is not None and now.changed:
        k = now.changed[0]
        m = len(now.links[k])-k[0].index(cell[0])
        direct = sum(scan(k) for k in sites.values())+2*m+2+4*sum(refresh(k) for k in sites.values())
        suffix = common+2*m+2+4*len(now.changed)
    # Re-intern compact (spelling, depth, outcome) records each time.
    # Use the suffix costs including two result fields for every reader.
    pooled = suffix + 4*p + n
    if old is not None:
        pooled += p  # Follow each old reference as part of the scan.
    if old is not None and keep and now.changed:
        direct += 4*n
        point += 4*n
        path += 4*p
        suffix += 4*p
    return [fresh, grouped, point, path, direct, suffix, pooled]


def report(project):
    sites, env = read(project)
    initial = Index(sites, env)
    base = prices(sites, None, initial)
    frames = {i for path, name in sites.values() for i in path}
    words = {name for _, name in sites.values()}
    print(project, len(sites), len(initial.links), len(initial.pool), len(frames), len(words))

    def check(old, cell, value):
        now = old.write(cell, value, suffix=True)
        for where, label in sites.items():
            if now.get(where) != trace(*label, now.env) or initial.get(where) != trace(*label, env):
                raise ValueError(where)
        return now

    def total(label, rows):
        print(label, [sum(a) for a in zip(*rows, strict=True)])

    print("setup", base)
    rows = [base]
    visits = touched = runs = 0
    for frame in frames:
        for word in words:
            cell = frame, word
            now = check(initial, cell, None if cell in env else (999, 999))
            rows.append(prices(sites, initial, now, cell))
            touched += len(now.changed)
            visits += sum(now.get(i) != initial.get(i) for i in sites)
            runs += now.runs
    print("exposure", len(rows)-1, visits, touched, runs)
    total("forks", rows)
    if project == "transfer":
        frame = 8, 11
        edits = [((frame, "x"), None), ((frame, "z"), frame),
                 ((frame, "z"), None), ((frame, "x"), frame)]
    else:
        b = (0, 0), "Rational"
        z = (7, 26), "Rational"
        box = (0, 0), "Box"
        unused = (7, 17), "dead"
        edits = [(z, z[0]), (b, None), (z, None), (((8, 19), "Box"), (8, 19)),
                 (b, env[b]), (b, env[b]), (((16, 18), "Box"), (16, 18)),
                 (box, None), (box, env[box]), (unused, unused[0]), (unused, None)]
    for repetitions in (1, 10):
        rows = [base]
        current = initial
        keep = True
        for cell, value in edits*repetitions:
            previous = current
            current = check(previous, cell, value)
            rows.append(prices(sites, previous, current, cell, keep))
            if current.changed:
                keep = False
        total(f"sequence-{len(rows)-1}", rows)


if __name__ == "__main__":
    report("enclosure")
    report("transfer")
