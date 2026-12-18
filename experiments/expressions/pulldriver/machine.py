"""Execute a listing with packed scalar values and explicit operand storage."""
from collections import Counter
from check import parse, execute
from observe import flatten


def read(lines, mode):
    keyword, name, init, tick = next(lines).split()
    assert (keyword, name) == ("object", mode)
    seed = parse(next(lines), int(init))
    step = parse(next(lines), int(tick))
    table = {}
    for _ in range(5):
        pc, op, dest = next(lines).split()
        table[pc] = op, dest
    assert set(table) == {"boot", "head", "body", "write", "back"}
    return seed, step, table


def width(v):
    return sum(map(width, v)) if isinstance(v, tuple) else 1


class Meter(Counter):
    def sample(self, temporary):
        live = self["outputs"] + self["buffer"] + temporary
        self["peak"] = max(self["peak"], live)

    def run(self, code, value, phase):
        stack = []
        local = Counter()

        def visit(block, v):
            self.sample(width(v) + sum(width(x) for x in stack))
            for op in block:
                if isinstance(op, tuple):
                    local["IF"] += 1
                    v = visit(op[0] if v[1] else op[1], v[0])
                elif op == "PUSH":
                    local[op] += 1
                    stack.append(v[1])
                    self["depth"] = max(self["depth"], len(stack))
                    v = v[0]
                elif op == "POP":
                    local[op] += 1
                    v = v, stack.pop()
                else:
                    if op == "DUP":
                        self["alloc"] += width(v)
                    elif op in ("LT", "ADD", "INC", "REM") or op.startswith("LIT("):
                        self["alloc"] += 1
                    v = execute([op], v, local)
                self.sample(width(v) + sum(width(x) for x in stack))
            return v

        result = visit(code, value)
        assert not stack
        self[phase] += local.total()
        self["dup"] += local["DUP"]
        return result

    def reserve(self, size):
        self["buffer"] += size
        self["alloc"] += size


def call(step, cursor, meter):
    (tag, payload), saved = meter.run(step, ((), cursor), "body")
    assert tag in (0, 1, 2)
    return (payload if tag == 2 else None), (saved if tag else None)


def snapshot(values, cursor):
    return list(values), [] if cursor is None else flatten(cursor)


def dispatch(image, requests, meter):
    seed, step, table = image
    cursor = staged = None
    values = []
    for boot, budget in [(True, 0)] + [(False, n) for n in requests]:
        pc = "boot" if boot else "head"
        for _ in range(4 * budget + 1 + boot):
            op, pc = table[pc]
            meter["control"] += 1
            if op == "INIT":
                cursor = meter.run(seed, (), "seed")
            elif op == "CHECK":
                if not budget or cursor is None:
                    yield snapshot(values, cursor)
                    break
                budget -= 1
            elif op == "CALL":
                staged, cursor = call(step, cursor, meter)
            elif op == "PUBLISH":
                if staged is not None:
                    values.append(staged)
                    meter["outputs"] += 2
                    staged = None
            elif op != "JUMP":
                raise ValueError(op)
        else:
            raise RuntimeError("out of gas")


def direct(image, requests, meter, materialize=False):
    """Host loop. Optionally store fixed-width events and copy retained pairs."""
    seed, step, _ = image
    cursor = meter.run(seed, (), "seed")
    values = []
    yield snapshot(values, cursor)
    for budget in requests:
        events = []
        while budget and cursor is not None:
            budget -= 1
            event, cursor = call(step, cursor, meter)
            if materialize:
                events.append(event)
                # Move the complete three-cell result into the event buffer.
                meter["buffer"] += 3
            elif event is not None:
                values.append(event)
                meter["outputs"] += 2
        if materialize:
            retained = []
            size = 0 if cursor is None else len(flatten(cursor))
            for event in events:
                meter["scans"] += 1
                if event is not None:
                    retained.append(event)
                    meter.reserve(2)
                    meter.sample(size)
            events.clear()
            meter["buffer"] = 2 * len(retained)
            for event in retained:
                meter["scans"] += 1
                values.append(event)
                meter["outputs"] += 2
                meter["alloc"] += 2
                meter.sample(size)
            retained.clear()
            meter["buffer"] = 0
        yield snapshot(values, cursor)
