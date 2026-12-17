"""Replay all instructions and compare each exit with simultaneous updates."""
from ast import literal_eval
from collections import Counter
import sys
from check import parse, execute


def flatten(x):
    if isinstance(x, tuple):
        return flatten(x[0]) + flatten(x[1])
    return [x]


def oracle(left, right, post, selected, budget):
    # Each row contains the seed, two affine rows, modulus and optional bound.
    a, b = left[0], right[0]
    saved = (0, 0)

    def view(state, source):
        _, u, v, _, _ = source
        if selected and u[0] + v[0] == u[1] + v[1]:
            return sum(state)
        return state

    def cursor():
        return (view(a, left), view(b, right)), saved

    yield cursor()
    for _ in range(budget):
        flag, value = saved
        z = b if flag else a
        _, u, v, modulus, end = right if flag else left
        x = sum(z)
        route = str(flag)
        if end is not None:
            route += str(int(x < end))
            if x >= end:
                yield route, ((0, (0, 0)), cursor())
                break

        def row(r):
            return r[0] * z[0] + r[1] * z[1] + r[2]

        advance = row(u), row(v)
        skip = bool(x % modulus if modulus else x)
        route += str(int(skip))
        output = 1, (0, 0)
        if flag:
            b = advance
            if not skip:
                output = 2, post(value, x)
                saved = 0, 0
        else:
            a = advance
            if not skip:
                saved = 1, x
        yield route, (output, cursor())


def validate(lines, label, left, right, post):
    _, name, init, body = next(lines).split()
    assert name == label
    prep = parse(next(lines), int(init))
    code = parse(next(lines), int(body))
    expected = oracle(left, right, post, name.endswith("-selected"), 44)
    seed_cost = Counter()
    state = execute(prep, (), seed_cost)
    assert sum(seed_cost.values()) == int(init)
    assert next(expected) == state
    assert flatten(state) == literal_eval(next(lines).removeprefix("seed "))
    cost = Counter()
    outputs = []
    pulls = 0
    for pulls, (route, result) in enumerate(expected, 1):
        cmd, fee, chosen, data = next(lines).split(maxsplit=3)
        assert cmd == "step" and chosen == route, (name, pulls, chosen, route)
        local = Counter()
        raw = execute(code, ((), state), local)
        if name in ("base-rich", "base-selected", "direct-rich", "direct-selected"):
            # Both arms start in the original environment.
            other = Counter()
            yes, no = code[-1]
            y = execute(yes, ((), state), other)
            n = execute(no, ((), state), other)
            assert (y if state[1][0] else n) == raw
            assert other["REM"] == 2
        assert raw == result, (name, pulls, raw, result)
        cells = literal_eval(data)
        assert cells == flatten(raw), (name, pulls, "Lean", cells, "expected", flatten(raw))
        assert int(fee) == sum(local.values())
        assert local["IF"] == len(route)
        assert local["REM"] == int(raw[0][0] != 0)
        cost.update(local)
        (tag, out), state = raw
        if tag == 2:
            outputs.append(out)
    assert next(lines).strip() == "finish"
    print(name, init, body, pulls, sum(cost.values()), len(outputs),
          *(cost[x] for x in ("REM", "LT", "INC", "ADD", "DUP")))


def twin(period, end=None):
    return (0, 0), (0, 1, 0), (1, 0, 1), period, end


def run(lines):
    rapid = (0, 0), (0, 1, 1), (2, 0, 1), 2, None
    for name, l, r in [
        ("direct", twin(2), twin(3)), ("base", twin(2), twin(3)),
        ("stop", twin(2), twin(3, 3)), ("last", twin(2), twin(3, 4)),
        ("mixed", rapid, twin(3)), ("twice", twin(2), twin(2)),
    ]:
        for mode in ["rich", "selected"]:
            validate(lines, name + "-" + mode, l, r,
                     (lambda a, b: (a+b, b)) if name == "mixed" else (lambda a, b: (a, b)))
    assert next(lines, None) is None


if __name__ == "__main__":
    run(iter(sys.stdin))
