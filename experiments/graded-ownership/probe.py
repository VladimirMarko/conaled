"""Finite design probes; not an implementation of either cited calculus."""
from fractions import Fraction
from itertools import combinations, product
import json


def require(condition, message):
    if not condition:
        raise ValueError(message)


class Heap:
    """Trusted runtime ledger. Integers are handles, not unforgeable capabilities."""
    def __init__(self):
        self.arrays = {}
        self.tokens = {}
        self.next_token = 0

    def token(self, resource, share):
        handle = self.next_token
        self.next_token += 1
        self.tokens[handle] = (resource, share)
        return handle

    def alloc(self, values):
        resource = len(self.arrays)
        self.arrays[resource] = list(values)
        return self.token(resource, Fraction(1))

    def get(self, handle):
        require(handle in self.tokens, 'stale handle')
        return self.tokens[handle]

    def split(self, handle):
        resource, share = self.get(handle)
        del self.tokens[handle]
        return self.token(resource, share / 2), self.token(resource, share / 2)

    def join(self, left, right):
        require(left != right, 'same handle twice')
        resource, x = self.get(left)
        other, y = self.get(right)
        require(resource == other, 'different provenance')
        require(x + y <= 1, 'excess permission')
        del self.tokens[left], self.tokens[right]
        return self.token(resource, x + y)

    def read(self, handle):
        resource, _ = self.get(handle)
        return tuple(self.arrays[resource])

    def write(self, handle, index, value):
        resource, share = self.get(handle)
        require(share == 1, 'write needs exclusive permission')
        self.arrays[resource][index] = value

    def invariant(self):
        return all(sum((s for r, s in self.tokens.values() if r == resource),
                       Fraction(0)) == 1 for resource in self.arrays)


def rejects(action):
    try:
        action()
    except ValueError:
        return
    raise AssertionError('misuse accepted')


def ownership_controls():
    heap = Heap()
    a, b = heap.alloc([1, 2]), heap.alloc([10, 20])
    x, y = heap.split(a)
    u, v = heap.split(b)
    rejects(lambda: heap.read(a))
    rejects(lambda: heap.write(x, 0, 9))
    rejects(lambda: heap.join(x, x))
    rejects(lambda: heap.join(x, u))
    # Removing provenance would accept two halves from distinct arrays.
    assert heap.get(x)[1] + heap.get(u)[1] == 1
    assert heap.invariant()
    a = heap.join(x, y)
    rejects(lambda: heap.read(x))
    heap.write(a, 0, 9)  # B remains shared while A is exclusively mutable.
    assert heap.read(u) == (10, 20)
    b = heap.join(u, v)
    heap.write(b, 1, 30)
    assert heap.read(a) == (9, 2) and heap.read(b) == (10, 30)
    assert heap.invariant()
    return 5


def permission_states():
    """All reachable quarter-unit partitions for TWO distinct resources.

    Unlike Heap.split's halves, this explores every positive integer split at
    denominator four. Tuples quotient away token names; stale handles are tested
    separately. No allocation/free/concurrent scheduler is explored here.
    """
    initial = ((4,), (4,))
    seen, todo, edges = {initial}, [initial], 0
    while todo:
        state = todo.pop()
        for resource, parts in enumerate(state):
            assert sum(parts) == 4 and all(p > 0 for p in parts)
            assert (4 in parts) == (parts == (4,))
            successors = []
            for i, p in enumerate(parts):
                for k in range(1, p):
                    successors.append(parts[:i] + parts[i+1:] + (k, p-k))
            for i, j in combinations(range(len(parts)), 2):
                successors.append(tuple(p for k, p in enumerate(parts)
                                        if k not in (i, j)) + (parts[i]+parts[j],))
            for replacement in successors:
                nxt = list(state)
                nxt[resource] = tuple(sorted(replacement))
                nxt = tuple(nxt)
                edges += 1
                if nxt not in seen:
                    seen.add(nxt)
                    todo.append(nxt)
    assert len(seen) == 25  # five integer partitions of four per resource
    return len(seen), edges


def inputs(bound):
    for n in range(bound + 1):
        yield from product((-1, 0, 2), repeat=n)


def array_clients():
    cases = 0
    for left, right in product(list(inputs(3)), repeat=2):
        # Independent immutable specification, including order and both outputs.
        expected = (tuple(x + sum(right) for x in left),
                    tuple(x + sum(left) for x in right))
        heap = Heap()
        a, b = heap.alloc(left), heap.alloc(right)
        a1, a2 = heap.split(a)
        b1, b2 = heap.split(b)
        ls, rs = sum(heap.read(a1)), sum(heap.read(b1))
        assert heap.read(a2) == left and heap.read(b2) == right
        a = heap.join(a1, a2)
        for i, x in enumerate(left):
            heap.write(a, i, x + rs)
        b = heap.join(b1, b2)
        for i, x in enumerate(right):
            heap.write(b, i, x + ls)
        assert (heap.read(a), heap.read(b)) == expected and heap.invariant()
        cases += 1
    return cases


def materialized(xs, f, keep):
    mapped, selected = [], []
    for x in xs:
        mapped.append(f(x))
    for y in mapped:
        if keep(y):
            selected.append(y)
    # Both lists remain live at return: count logical element slots, not bytes.
    return tuple(selected), len(mapped) + len(selected)


def fused(xs, f, keep):
    result = ()  # output observer, excluded equally from intermediate accounting
    for x in xs:
        y = f(x)
        if keep(y):
            result += (y,)
    return result, 0


def fused_sum(xs):
    total = 0
    for x in xs:
        y = 2*x+1
        if y > 0:
            total += y
    return total


def fusion_cases():
    cases = 0
    for xs in inputs(6):
        expected = tuple(2*x+1 for x in xs if (2*x+1) > 0)
        plain, slots = materialized(xs, lambda x: 2*x+1, lambda y: y > 0)
        compact, zero = fused(xs, lambda x: 2*x+1, lambda y: y > 0)
        assert plain == compact == expected
        assert sum(plain) == sum(compact) == fused_sum(xs) == sum(expected)
        assert slots == len(xs) + len(expected) and zero == 0
        cases += 1
    # Effect-order witness: interleaving changes a predicate's observed state.
    def effectful(run):
        calls = []
        def f(x):
            calls.append(x)
            return x
        return run((1, 2), f, lambda _: len(calls) == 2)[0]
    assert effectful(materialized) == (1, 2)
    assert effectful(fused) == (2,)
    return cases


if __name__ == '__main__':
    states, edges = permission_states()
    print(json.dumps({'permission_states': states, 'generated_transitions': edges,
                      'rejected_misuses': ownership_controls(),
                      'two_array_cases': array_clients(),
                      'fusion_cases': fusion_cases(),
                      'negative_controls': ['cross-resource numeric join',
                                            'effectful fusion changes result']}, indent=2))
