"""Check budgets against known match positions without executing a filter."""
import sys


def expected(period, budget):
    count = 0 if budget < 2 else 1 + (budget - 2) // (2 + period)
    left = 0 if not count else 2 * (count - 1) + 1
    right = 0 if not count else period * (count - 1) + 1
    remaining = budget - left - right
    left += min(remaining, 2 * count + 1 - left)
    right = budget - left
    held = 2 * count + 1 if left > 2 * count else 0
    pairs = [value for i in range(count) for value in (2 * i, period * i)]
    return [
        period, budget,
        left // 2, (left + 1) // 2, right // 2, (right + 1) // 2, held,
        left, right, held, count, count, *pairs, *pairs,
    ]


def main():
    cases = ((p, k) for p in (3, 4) for k in range(130))
    for line, (period, budget) in zip(sys.stdin, cases, strict=True):
        if list(map(int, line.split())) != expected(period, budget):
            raise ValueError((period, budget, line))
    print("Both machines agreed with 260 independent prefix and cursor checks")


if __name__ == "__main__":
    main()
