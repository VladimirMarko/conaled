"""Count complete candidate tables, product visits and edges on the same inputs."""
from collections import deque
from dataclasses import dataclass
from itertools import product


@dataclass(frozen=True)
class Table:
    width: int
    start: int
    rows: tuple
    labels: tuple

    def __post_init__(self):
        n = len(self.labels)
        assert 0 <= self.start < n and len(self.rows) == n * self.width
        assert all(0 <= s < n for s in self.rows)

    def next(self, s, i):
        return self.rows[self.width * s + i]


@dataclass
class Work:
    candidates: int = 0
    vertices: int = 0
    edges: int = 0
    peak_states: int = 0


def verify(a, b, candidate, cost):
    """Run the full three-machine verifier independently from the labelling pass."""
    cost.candidates += 1
    start = a.start, b.start, candidate.start
    todo = deque([start])
    seen = {start}
    while todo:
        x, y, z = todo.popleft()
        cost.vertices += 1
        cost.peak_states = max(cost.peak_states, len(seen))
        if a.labels[x] and b.labels[y] != candidate.labels[z]:
            return False
        for i in range(a.width):
            cost.edges += 1
            state = a.next(x, i), b.next(y, i), candidate.next(z, i)
            if state not in seen:
                seen.add(state)
                todo.append(state)
    return True


def force(a, b, n, start, rows, cost):
    """Try both output constraints as they arise and stop on a contradiction."""
    cost.candidates += 1
    labels = [None] * n
    stack = [(a.start, b.start, start)]
    seen = set(stack)
    while stack:
        x, y, z = stack.pop()
        cost.vertices += 1
        cost.peak_states = max(cost.peak_states, len(seen))
        if a.labels[x]:
            value = b.labels[y]
            if labels[z] is not None and labels[z] != value:
                return None
            labels[z] = value
        for i in range(a.width):
            cost.edges += 1
            state = a.next(x, i), b.next(y, i), rows[z * a.width + i]
            if state not in seen:
                stack.append(state)
                seen.add(state)
    return Table(a.width, start, rows, tuple(map(bool, labels)))


def compare(name, a, b, expected, winners):
    assert a.width == b.width
    full, reduced = Work(), Work()
    for n in range(1, len(b.labels) + 1):
        total = usable = 0
        first = None
        for start in range(n):
            for rows in product(range(n), repeat=n * a.width):
                valid = 0
                for bits in product((False, True), repeat=n):
                    valid += verify(a, b, Table(a.width, start, rows, bits), full)
                candidate = force(a, b, n, start, rows, reduced)
                assert bool(valid) == (candidate is not None)
                total += valid
                if candidate is not None:
                    usable += 1
                    first = first or candidate
        if first is not None:
            assert n == expected and (total, usable) == winners
            check = Work()
            assert verify(a, b, first, check)
            print(name, n, total, usable, first)
            print("tables", full)
            print("forced", reduced)
            print("verification", check)
            return
    raise AssertionError("the original tagger is a solution")


def main():
    gaps = Table(1, 0, (1, 2, 3, 4, 5, 5), (False, False, True, False, True, False))
    threshold = Table(1, 0, (1, 2, 3, 4, 4), (False,) * 4 + (True,))
    zeros = Table(2, 1, (0, 0, 1, 0), (False, True))
    pulse = Table(2, 0, (1, 0, 2, 0, 0, 0), (False, True, False))
    compare("gaps", gaps, threshold, 3, (12, 6))
    compare("pulse", zeros, pulse, 3, (162, 162))


if __name__ == "__main__":
    main()
