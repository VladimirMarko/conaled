from groups import expand


def check():
    item = "(library (Init) (Nat add) add)"
    table = {"Numbers": item + "\n(library (Init) (Nat) N)\n"}
    body = "(def f ((n N)) N (add n n))\n"
    assert expand("@Numbers N add\n" + body, table) == (
        "(library (Init) (Nat) N)\n" + item + "\n" + body,
        [(1, "Numbers", 2), (1, "Numbers", 1), (2, "", 0)],
    )


if __name__ == "__main__":
    check()


def refusal(source, text, message):
    try:
        expand(source, {"Numbers": text})
    except ValueError as error:
        assert message in str(error), str(error)
    else:
        raise AssertionError(source)


if __name__ == "__main__":
    numbers = "(library (Init) (Nat) N)\n"
    refusal("@Numbers N N\n", numbers, "line 1: duplicate N")
    refusal("@Numbers N\n", numbers * 2, "Numbers:2: duplicate N")
    refusal("@Numbers law\n", numbers, "line 1: unknown Numbers.law")
    refusal("@Numbers\n", numbers, "line 1: expected group and members")
