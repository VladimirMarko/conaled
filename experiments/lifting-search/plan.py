"""Bounded suggestions for diagonal problems. Lean checks the emitted terms."""

from dataclasses import dataclass


@dataclass(frozen=True)
class Square:
    # Functor names from outermost to innermost, followed by a base arrow.
    left: tuple[str, ...]
    right: tuple[str, ...]


@dataclass(frozen=True)
class Adjunction:
    left: str
    right: str
    proof: str
    requires: frozenset[str] = frozenset()
    cost: int = 1

    def moves(self, goal):
        if goal.left[0] == self.left and len(goal.left) > 1:
            yield "right", Square(goal.left[1:], (self.right,) + goal.right)
        if goal.right[0] == self.right and len(goal.right) > 1:
            yield "left", Square((self.left,) + goal.left, goal.right[1:])


@dataclass(frozen=True)
class Lemma:
    goal: Square
    proof: str
    requires: frozenset[str]
    observation: str = "diagonal"
    cost: int = 1


def suggest(goal, adjunctions, lemmas, available, depth=3, observation="diagonal"):
    """Return successful Lean expressions and a trace of rejected branches."""
    trace, answers = [], []

    def visit(current, square, path, seen, cost):
        trace.append(f"{current} using {path}")
        for lemma in lemmas:
            if lemma.goal != current:
                continue
            missing = lemma.requires - available
            if missing:
                trace.append(f"{lemma.proof} needs {sorted(missing)}")
                continue
            if observation != lemma.observation:
                trace.append(f"{lemma.observation} cannot certify {observation}")
                continue
            term = f"{lemma.proof} {square}"
            for side, proof, source in reversed(path):
                term = (f"Nonempty.map ({source}.{side}AdjointLiftStructEquiv "
                        f"{proof}).symm ({term})")
            # Successful branches discharge all premises and preserve the
            # requested observation. Prefer fewer transports, then lower cost.
            answers.append((len(path), cost + lemma.cost, term))
        if len(path) >= depth:
            trace.append("depth limit")
            return
        for adj in adjunctions:
            for side, nxt in adj.moves(current):
                if nxt in seen:
                    trace.append(f"cycle to {nxt}")
                    continue
                missing = adj.requires - available
                if missing:
                    trace.append(f"{adj.proof} needs {sorted(missing)}")
                    continue
                visit(nxt, f"({square}.{side}_adjoint {adj.proof})",
                      path + [(side, adj.proof, square)], seen | {nxt}, cost + adj.cost)

    visit(goal, "s", [], {goal}, 0)
    return sorted(answers), trace


if __name__ == "__main__":
    mixed = Square(("constant", "leaf"), ("q",))
    point = Square(("leaf",), ("points", "q"))
    adj = Adjunction("constant", "points", "constantMode.adjunction")
    lift = Lemma(point, "atPoint hF", {"lawful"})
    plans, log = suggest(mixed, [adj], [lift], {"lawful"})
    assert any("cycle" in step for step in log)
    assert len(plans) == 1
    print(*log, plans[0], sep="\n")
    for start, rules, facts in [
        (mixed, [adj], [lift]),
        (point, [Adjunction("constant", "points", "adj", {"counit"})],
         [Lemma(mixed, "back", set())]),
        (mixed, [], [Lemma(mixed, "ends", set(), "endpoints")]),
    ]:
        plans, log = suggest(start, rules, facts, set())
        assert not plans
        print(*log, sep="\n")
