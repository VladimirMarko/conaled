"""Predict the per-workload source tariffs from request lengths alone."""
import sys


def predict(ns):
    k = max(ns, default=0)
    lengths = [max(ns[:i], default=0) for i in range(len(ns))]
    visits = lambda n: max(0, 3*n - 2)
    reads = lambda n: 3*n*(n-1)//2
    cells = lambda n: n*(n+1)//2
    direct = len(ns), 0, sum(ns), 0, sum(ns)
    fresh = (len(ns), sum(map(visits, ns)), sum(ns),
             sum(map(reads, ns)), sum(map(cells, ns)) + sum(ns))
    retained = (1, visits(k), k, reads(k) + sum(lengths) + sum(ns), cells(k) + sum(ns))
    return f"{(len(ns), sum(ns), k)} {direct} {fresh} {retained}"


for requests, row in zip([[], [0], [4,4], [4,1,0,6], [64,1], [64]*16, list(range(65))],
                         sys.stdin, strict=True):
    if predict(requests) != row.strip():
        raise ValueError((requests, predict(requests), row))
    print(row.strip())
