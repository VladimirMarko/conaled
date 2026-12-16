from move import Span, transplant
from nested import Index, read, trace, keys

def count(name, source, target):
    old = Index(*read(name))
    graft = transplant(old, source, target)
    new = graft.index
    target_scan = next(k for k, p in enumerate(old.sites, 1) if p in target)
    first = next(path for p, (path, _) in old.sites.items() if p in target)
    walked = len(first)
    writes = 0
    shared = {}
    full = 0
    local = 0
    changed = 0
    redirected = 0
    for point, (path, word) in new.sites.items():
        old_point = graft.anchors[point]
        earlier = old.sites[old_point][0]
        walked += len(earlier)
        writes += len(path)
        answer = old.get(old_point)[-1]
        local += int(answer != 'stop' and answer in source)
        direct = trace(path, word, old.env)
        full += len(keys(path, word, direct))
        if (path, word) not in shared:
            shared[path, word] = trace(path, word, old.env)
        if direct != shared[path, word] or direct != new.get(point):
            raise ValueError(point)
        changed += int(old.get(old_point)[-1] != new.get(point)[-1])
        redirected += int(keys(earlier, word, old.get(old_point))
                          != keys(path, word, new.get(point)))
    records = new.records.values()
    grouped = sum(len(keys(p, w, rec)) for (p, w), rec in shared.items())
    repair = sum(len(rec) - (rec[-1] == 'stop') for rec in graft.searches.values())
    return [target_scan + len(old.sites), walked, len(new.sites), writes,
            local, changed, redirected, full, grouped, repair, sum(map(len, records))]

if __name__ == '__main__':
    print(count('transfer', Span((7, 17), (7, 56)), Span((8, 17), (8, 56))))
    print(count('enclosure', Span((8, 12), (8, 73)), Span((18, 3), (18, 36))))
