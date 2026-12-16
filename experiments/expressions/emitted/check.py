"""Read the printed instruction bodies without using the Lean interpreter."""
from collections import Counter
import sys


def block(words):
    body = []
    for token in words:
        if token in ("END", "ELSE"):
            return body, token
        if token == "IF":
            yes, middle = block(words)
            no, end = block(words)
            assert middle == "ELSE" and end == "END"
            body.append((yes, no))
        else:
            body.append(token)
    return body, None


def parse(line, size):
    words = line.split()
    assert len(words) - words.count("END") - words.count("ELSE") == size
    result, last = block(iter(words))
    assert last is None
    return result


def execute(code, value, counts):
    stack = []

    def run(body, v):
        for op in body:
            if isinstance(op, tuple):
                counts["IF"] += 1
                v = run(op[0] if v[1] else op[1], v[0])
                continue
            counts[op] += 1
            if op == "DROP":
                v = ()
            elif op == "DUP":
                v = (v, v)
            elif op == "FST":
                v = v[0]
            elif op == "SND":
                v = v[1]
            elif op == "SWAP":
                v = (v[1], v[0])
            elif op == "PUSH":
                stack.append(v[1])
                v = v[0]
            elif op == "POP":
                v = (v, stack.pop())
            elif op == "LT":
                v = int(v[0] < v[1])
            elif op == "INC":
                v += 1
            elif op == "ADD":
                v = sum(v)
            elif op == "REM":
                v = v[0] % v[1] if v[1] else v[0]
            else:
                assert op.startswith("LIT(") and op.endswith(")") and v == ()
                v = int(op[4:-1])
        return v

    answer = run(code, value)
    assert not stack
    return answer


def reference(p, q, limit, n):
    i = j = 0
    held = None
    labels = []
    for _ in range(n):
        if held is None:
            if i == 0 or p and i % p == 0:
                held = i
            i += 1
        else:
            if j == limit:
                return "done", labels
            if j == 0 or q and j % q == 0:
                labels.append((held, j))
                held = None
            j += 1
    return f"{i}:{j}:{int(held is not None)}:{held or 0}", labels


def test(lines, p, q, kind, limit):
    setup, tag, begin, size = next(lines).split()
    assert (setup, tag) == ("setup", kind)
    seed = parse(next(lines), int(begin))
    tick = parse(next(lines), int(size))
    state = execute(seed, (), Counter())
    labels = []
    cost = Counter()
    budget = pulls = 0
    for chunk in [0, 6, 0, 1, 4, 1, 32]:
        budget += chunk
        for _ in range(chunk):
            if state is None:
                break
            pulls += 1
            (tag, value), state = execute(tick, ((), state), cost)
            assert tag in (0, 1, 2)
            if tag == 0:
                state = None
            elif tag == 2:
                labels.append(value)
        cursor, expected = reference(p, q, limit, budget)
        assert labels == expected
        if state is None:
            assert cursor == "done"
        else:
            (i, j), (f, x) = state
            if kind == "paired":
                i, j = sum(i), sum(j)
            assert cursor == f"{i}:{j}:{f}:{x}"
        totals = (pulls, sum(cost.values()), cost["INC"], cost["ADD"], cost["REM"], cost["LT"])
        report = [kind, *map(str, totals), cursor, "[" + ",".join(f"{x}:{y}" for x, y in labels) + "]"]
        assert next(lines).split() == report, report


def main(lines):
    for p, q in [(2, 3), (2, 4), (1, 0), (9, 11)]:
        assert next(lines).strip() == f"trial {p} {q}"
        for kind, limit in [("paired", None), ("scalar", None), ("limit3", 3), ("limit4", 4)]:
            test(lines, p, q, kind, limit)
    assert next(lines, None) is None
    print("16 listings, 112 checkpoints and costs agree")


if __name__ == "__main__":
    main(iter(sys.stdin))
