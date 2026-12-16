"""Independent predictions in the source tariff, excluding fixed analysis."""
import sys

lines = iter(sys.stdin)


def check(*out):
    actual = next(lines).strip()
    expected = " ".join(map(str, out))
    if actual != expected:
        raise ValueError((expected, actual))


def fresh(n):
    return max(0, 3*n - 2), 3*n*(n-1)//2, n*(n+1)//2


for ns in [[], [0], [4,4], [4,1,0,6], [64,1], [64]*16, list(range(65)), [64,0,1,64,65]]:
    total = sum(ns)
    k = max(ns, default=0)
    work = [fresh(n) for n in ns]
    visits, reads, copies = fresh(k)
    prior = sum(max(ns[:i], default=0) for i in range(len(ns)))
    steps = sum(v for v, _, _ in work)
    check((len(ns), 0, total, 0, total),
          (len(ns), steps, total, sum(r for _, r, _ in work), total + sum(c for _, _, c in work)),
          (1, visits, k, reads + prior + total, copies + total),
          (len(ns), steps, total, 2 * total - sum(n > 0 for n in ns), 3 * total))

for ns in [[], [1,0,2,1], [3,2,4], [16,16]]:
    for changed in [False, True]:
        x = y = acc = 0
        replies = []
        for length in ns:
            chunk = []
            for _ in range(length):
                chunk.append((x, y, acc))
                acc += x + y
                x, y = (y+1, 2*x+1) if changed else (y, x+1)
            replies.append(chunk)
        n = sum(ns)
        k = max(0, n-1)
        check((0, 2*n+5*k, 2*n+k, 3*k, 4*n), (n,) + (min(1,n),)*3, replies)

for width in [1, 8, 32, 64]:
    visits = full_reads = window_reads = cells = total = 0
    for i in range(64):
        visits += i+1 if i < width else width+3
        full_reads += 2*i + 2*max(0, i-width+1)
        window_reads += min(width-1, i) + (2*width if i >= width else 0)
        cells += min(width, i+1)
        total += 2 ** (i // width)
    check((0, visits, 64, full_reads, 2144), (0, visits, 64, window_reads, cells+64),
          width, total)

if next(lines, None) is not None:
    raise ValueError("unexpected output")
