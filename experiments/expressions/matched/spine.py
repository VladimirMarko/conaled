"""Read grouping from the author's body independently of the generated declaration."""
import re


def calls(body, lean):
    tokens = iter(re.findall(r"hB\.transport|[a-zA-Z][a-zA-Z0-9]*|[()]", body))
    earlier = "v"
    transport, start = ("hB.transport", "hu") if lean else ("transport", "u")

    def read():
        head = next(tokens)
        if head == start:
            return []
        if head == "(":
            inner = read()
            if next(tokens) != ")":
                raise ValueError("expected a closing parenthesis")
            return inner
        if head not in (earlier, transport):
            raise ValueError("expected transport or v")
        if head == earlier:
            skip, arity = (4 if lean else 0), 2
        else:
            skip, arity = (2 if lean else 1), 1
        for _ in range(skip):
            next(tokens)
        group = ""
        for _ in range(arity):
            token = next(tokens)
            group += token.removeprefix("h") if lean else token
        return read() + [group]

    try:
        groups = read()
        if next(tokens, ""):
            raise ValueError("unexpected trailing argument")
        return groups
    except StopIteration:
        raise ValueError("incomplete application") from None
