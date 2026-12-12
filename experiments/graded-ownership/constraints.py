"""Measure explicit and existential grade checks on the fixed cases of #776."""

from itertools import product
from statistics import median
from time import perf_counter_ns as clock

# Straight-line terms. A tuple is (operator, left, right).
# Integer indices 0..e-1 are holes, e..e+a-1 are universal.
def shape(t, width):
    match t:
        case 'x' | 'u' | '0':
            return True
        case ('+', s, r):
            return shape(s, width) and shape(r, width)
        case ('*', int(i), s):
            return type(i) is int and 0 <= i < width and shape(s, width)
        case _:
            return False

def counts(t):
    match t:
        case 'x': return lambda v: (1,0)
        case 'u': return lambda v: (0,1)
        case '0': return lambda v: (0,0)
        case ('+', s, r):
            f, g = counts(s), counts(r)
            def pair(v):
                x, u = f(v)
                y, w = g(v)
                return x+y, u+w
            return pair
        case ('*', i, s):
            f = counts(s)
            def scale(v):
                x, u = f(v)
                return v[i]*x, v[i]*u
            return scale

def sample(t, witness, a, goal, infer, budget=10000, limit=10**9):
    """Return status, visited valuations and three phase times in nanoseconds."""
    e = len(witness)
    start = clock()
    if (not shape(t, e+a) or
            (not infer and any(type(i) is not int or not 0 <= i < 3 for i in witness))):
        return ('rejected', 0, clock()-start, 0, 0)
    typed = clock()
    use = counts(t)
    generated = clock()
    def result(status):
        return status, n, typed-start, generated-typed, clock()-generated
    n = 0
    candidates = product(range(3), repeat=e) if infer else [witness]
    for h in candidates:
        for p in product(range(3), repeat=a):
            if clock()-generated >= limit:
                return result('timeout')
            if n >= budget:
                return result('unknown')
            n += 1
            if use(h+p) != (1, goal(p)):
                break
        else:
            return result('sat' if infer else 'valid')
    return result('unsat' if infer else 'invalid')



def main():
    zero = lambda p: 0
    twice = lambda p: 2
    update = ('+', 'x', ('*', 0, 'u'))
    cases = [
        ('unused', ('+', 'x', '0'), (), 0, zero),
        ('discard', '0', (), 0, zero),
        ('duplicate', ('+', 'x', 'x'), (), 0, zero),
        ('double', update, (2,), 0, twice),
        ('wrong', update, (1,), 0, twice),
        ('nested', ('+', 'x', ('*', 0, ('*', 1, 'u'))), (2,2), 0, lambda p: 4),
        ('poly', ('+', 'x', ('*', 1, ('*', 0, 'u'))), (1,), 1, lambda p: p[0]),
        ('uniform', update, (0,), 1, lambda p: p[0]),
        ('effect', ('write', 'x', 'u'), (), 0, zero),
        ('cutoff', update, (2,), 0, twice, 1),
        ('expired', update, (2,), 0, twice, 10000, 0)]
    t = 'x'
    for i in range(9):
        t = ('+', t, ('*', i, 'u'))
        n = i+1
        if n in (2,4,6,8,9):
            cases.append((f'sum{n}', t, (2,)*n, 0, lambda p,n=n: 2*n))
    print('case,route,status,valuations,typing_ns,generation_ns,solving_ns')
    for name, expr, h, a, goal, *limits in cases:
        for infer in (False, True):
            rows = [sample(expr,h,a,goal,infer,*limits) for _ in range(12)]
            status, n, *times = zip(*rows[1:])
            print(name, 'infer' if infer else 'explicit', status[0], n[0],
                  *map(median,times), sep=',')


if __name__ == '__main__':
    main()
