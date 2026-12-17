"""Check every transition after the independent change."""
import sys
from ast import literal_eval
from collections import Counter
from observe import flatten, parse, execute


def reference(small):
    x, y = 1, 0
    a, b = 0, 1
    pending = None

    def state():
        return ((x, y), a+b if small else (a, b)), (int(pending is not None), pending or 0)

    yield state()
    for _ in range(44):
        payload = (0, 0)
        tag = 1
        if pending is None:
            p = x+y
            if p >= 19:
                yield '00', ((0, payload), state())
                return
            x, y = x+y+1, x+2
            if p % 5 == 0:
                pending = p
            route = '011' if pending is None else '010'
        else:
            q = a+b
            if q >= 40:
                yield '10', ((0, payload), state())
                return
            a, b = b+2, a+1
            if q % 4 == 0:
                payload = ((pending+q) % 7, int(pending < q))
                pending = None
                tag = 2
            route = '110' if tag == 2 else '111'
        yield route, ((tag, payload), state())


def verify(lines, small):
    _, name, seed, cost = next(lines).split()
    assert name == ("change-selected" if small else "change-rich")
    init, code = parse(next(lines), int(seed)), parse(next(lines), int(cost))
    states = reference(small)
    calls = Counter()
    state = execute(init, (), calls)
    assert sum(calls.values()) == int(seed) and state == next(states)
    assert flatten(state) == literal_eval(next(lines).removeprefix("seed "))
    labels = []
    prices = Counter()
    for index, (route, expected) in enumerate(states, 1):
        _, fee, chosen, data = next(lines).split(maxsplit=3)
        local = Counter()
        out = execute(code, ((), state), local)
        assert out == expected, (name, index, out, expected)
        cells = literal_eval(data)
        assert cells == flatten(out), (name, index, "Lean", cells, "expected", flatten(out))
        assert chosen == route and local["IF"] == len(route)
        assert sum(local.values()) == int(fee)
        (tag, label), state = out
        assert local["REM"] == tag and local["LT"] == 1 + (tag == 2)
        if tag == 2:
            labels.append(label)
        if index == 6:
            assert state[1] == (1, 10)
        prices.update(local)
    assert index == 10 and tag == 0 and labels == [(2, 0), (5, 1)]
    assert next(lines).strip() == "finish"
    print(name, seed, cost, index, sum(prices.values()), len(labels),
          *(prices[x] for x in ("REM", "LT", "INC", "ADD", "DUP")))


if __name__ == "__main__":
    verify(sys.stdin, False)
    verify(sys.stdin, True)
    assert next(sys.stdin, None) is None
