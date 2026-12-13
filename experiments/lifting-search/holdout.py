from plan import Adjunction, Lemma, Square, suggest

goal = Square(("ab", "free", "i"), ("p",))
rules = [Adjunction("free", "carrier", "GrpCat.adj"),
         Adjunction("ab", "group", "GrpCat.abelianizeAdj")]
lemma = Lemma(Square(("i",), ("carrier", "group", "p")), "extend hi hp",
              {"injective", "surjective"})
answers, trace = suggest(goal, rules, [lemma], {"injective", "surjective"})
print(*trace, answers[0][2], sep="\n")
# A whole filler is stronger than endpoint agreement.

goal = Square(("boundary",), ("display",))
answers, trace = suggest(goal, [], [Lemma(goal, "ends", set(), "endpoints")],
                         set(), observation="whole filler")
assert not answers
print(*trace, sep="\n")

# Regression controls using the frozen engine. At equal depth, rank by
# declared checking cost. A cheaper result of weaker strength is unusable.
square = Square(("i",), ("p",))
options = [Lemma(square, "slow", set(), cost=5),
           Lemma(square, "weak", set(), "endpoints", cost=0),
           Lemma(square, "quick", set(), cost=2)]
ranked, _ = suggest(square, [], options, set())
assert ranked == [(0, 2, "quick s"), (0, 5, "slow s")]
