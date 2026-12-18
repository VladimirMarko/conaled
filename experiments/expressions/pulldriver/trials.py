"""Fresh requests to installed Lean definitions, checked at every slice."""
from ast import literal_eval
from collections import Counter
import os
import secrets
import subprocess
from machine import Meter, direct, dispatch, read, snapshot
from observe import oracle, twin


def expected(row, selected):
    kind, x, y, u, v, p, q, limit, *budgets = row
    if kind:
        left = (x, y), (1, 1, 1), (1, 0, 2), 5, 19
        right = (u, v), (0, 1, 2), (1, 0, 1), 4, 40

        def post(a, b):
            return (a + b) % 7, int(a < b)
    else:
        left = (x, y), *twin(p)[1:]
        right = (u, v), *twin(q, limit - 1 if limit else None)[1:]

        def post(a, b):
            return a, b

    source = oracle(left, right, post, selected, sum(budgets))
    cursor = next(source)
    values = []
    yield snapshot(values, cursor)
    for n in budgets:
        for _ in range(n):
            if cursor is None:
                break
            _, ((tag, out), cursor) = next(source)
            if tag == 2:
                values.append(out)
            if tag == 0:
                cursor = None
        yield snapshot(values, cursor)


def effects():
    # Finite pure map/filter/ordered fold and a second observer.
    for xs in ([], [1, 3], [2, 2, 0], [2, 1, 0]):
        mapped = [x + 1 for x in xs]
        kept = [y for y in mapped if y % 2]
        fused = []
        for x in xs:
            y = x + 1
            if y % 2:
                fused.append(y)
        assert fused == kept and sum(fused) == sum(kept)

    def read_pair(eager):
        calls = []

        def take(side):
            calls.append(side)
            return None if side == "left" else len(calls)

        right = take("right") if eager else None
        left = take("left")
        if left is None:
            return [], calls
        return [(left, right if eager else take("right"))], calls

    assert read_pair(False) == ([], ["left"])
    assert read_pair(True) == ([], ["right", "left"])
    source = range(3)
    one = iter(source)
    assert list(zip(one, one)) == [(0, 1)]
    assert list(zip(source, source)) == [(0, 0), (1, 1), (2, 2)]


def check(lines, name, row, mode):
    image = read(lines, mode)
    budgets = row[8:]
    answers = list(expected(row, mode == "selected"))
    for answer in answers:
        assert tuple(map(literal_eval, next(lines).split("|"))) == answer
    vm, plain, stored = Meter(), Meter(), Meter()
    assert list(dispatch(image, budgets, vm)) == answers
    assert list(direct(image, budgets, plain)) == answers
    assert list(direct(image, budgets, stored, True)) == answers
    assert vm["control"] == 2 + len(budgets) + 4 * (stored["scans"] - vm["outputs"] // 2)
    assert vm == plain + Counter(control=vm["control"])
    for field in ("seed", "body", "depth", "outputs", "dup"):
        assert stored[field] == vm[field]
    assert stored["alloc"] == vm["alloc"] + 2 * vm["outputs"]
    assert stored["peak"] >= vm["peak"]
    restart = Meter()
    assert list(dispatch(image, [sum(budgets)], restart))[-1] == answers[-1]
    assert restart["body"] == vm["body"]
    # Abandon each session and ask for each absolute prefix from scratch.
    cold = Meter()
    for i, answer in enumerate(answers[1:], 1):
        assert list(dispatch(image, [sum(budgets[:i])], cold))[-1] == answer
    if name == "held":
        assert answers[1] == answers[2] == ([(0, 0)], [3, 3, 1, 2] if mode == "selected"
                                           else [1, 2, 1, 2, 1, 2])
        assert answers[3][0][-1] == (2, 3)
        bad = image[0], image[1], dict(image[2], back=("JUMP", "back"))
        try:
            list(dispatch(bad, [1], Meter()))
        except RuntimeError as error:
            assert str(error) == "out of gas"
        else:
            raise AssertionError("ignored jump target")
    if name == "change":
        assert answers[-1] == ([(2, 0), (5, 1)], [])
    if name == "same":
        assert answers[-1][0][:2] == [(0, 0), (2, 2)]
    print(name, mode, *(vm[k] for k in FIELDS), stored["alloc"], stored["peak"],
          stored["scans"], cold["seed"] + cold["body"])



FIELDS = "seed body control dup alloc peak depth outputs".split()
fresh = os.environ.get("PULL_FRESH") or " ".join(str(secrets.randbelow(17)) for _ in range(4))
seeds = list(map(int, fresh.split()))
assert len(seeds) == 4 and min(seeds) >= 0
print("PULL_FRESH", *seeds)
cases = {
    "zero": [0, 0, 0, 0, 0, 2, 3, 0, 0],
    "held": [0, 0, 0, 0, 0, 2, 3, 0, 6, 0, 1, 25],
    "bulk": [0, 0, 0, 0, 0, 2, 3, 0, 32],
    "same": [0, 0, 0, 0, 0, 2, 2, 0, 32],
    "silence": [0, 1, 0, 0, 0, 0, 3, 0, 32],
    "stop": [0, 0, 0, 0, 0, 2, 3, 1, 2, 10],
    "change": [1, 1, 0, 0, 1, 0, 0, 0, 6, 0, 3, 1, 99],
    "fresh": [0, *seeds, 2, 5, 0, 1, 0, 7, 20],
}
effects()
env = dict(os.environ, PULL_REQUESTS="\n".join(" ".join(map(str, r)) for r in cases.values()))
text = subprocess.check_output(["lean", "-j2", "DriverMain.lean"], env=env, text=True)
with open("objects", "w") as log:
    log.write(text)
lines = iter(text.splitlines())
print("case mode", *FIELDS, "storedAlloc storedPeak scans coldStack")
for name, row in cases.items():
    for mode in ("full", "selected"):
        check(lines, name, row, mode)
assert next(lines, None) is None
