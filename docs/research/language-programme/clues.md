# Searching by stream columns

A finite observation can refute an identity even when comparing two
letters for equality is out of reach. Start with two
[semigroup expressions](positive.md) whose letters are Boolean streams.
For each coordinate, read that bit from every occurrence in order.
A different column gives a finite countermodel. Equal lengths and a run
of matching columns give a precise partial answer.

```lean
open Cut
#eval ((beginSearch first second).more 17).answer
#eval (((beginSearch first second).more 17).more 1).answer
#eval (Hint.column 17).verify first second
```

The first call returns unknown with next coordinate 17. The second finds
that very coordinate. The last call checks the countermodel independently
of the search. It also works for an externally supplied coordinate.
The [scanner](../../../experiments/expressions/clues/Scan.lean) constructs
the seed from the first word and runs the old
[finite model checker](../../../experiments/expressions/finite/Extract.lean)
on both original trees. A false result from this checker rules out that
particular proposed separation. Try another model or resume the search.

## What the budget buys

[Start once](../../../experiments/expressions/clues/Resume.lean).
Keep the session alongside its two source expressions. The session
caches the two words and carries proofs that they are the ones supplied
and that its current answer equals a fresh search. The answer alone
cannot justify skipping a prefix on another problem. The length check
at setup can already give a witness with a zero budget.

Each additional unit permits one comparison of whole columns. A failed
comparison stops the scan. Further requests keep the same witness.
`advance_add` proves that arbitrary chunks have the effect of their sum.
`Session.eventual` takes a specific differing coordinate and a cumulative
budget strictly greater than that coordinate. It guarantees a verified
witness, possibly earlier than the one supplied.

## What remains possible

An unknown result after n columns is equivalent to equal mapped words
for **every** Boolean observer that depends only on the first n bits.
The [prefix theorem](../../../experiments/expressions/clues/Prefix.lean)
works even at zero, where a constant observer still sees word length.
The reverse direction uses just the individual coordinates and length.

Every nonempty word can give the same bounded observations as a pair
that separates at the next column. Pad the first letter with zeroes
after its observed prefix, keep the other letters, and compare this
word with itself or with a copy whose first letter changes at n.
`ambiguous` proves both claims. This argument concerns information in
the observed prefixes alone. An author may know more, such as that
both occurrences came from a common definition.

To conclude validity supply evidence that agreement on these prefixes
forces equality for each cross-word pair of letters. For instance, a
[common positive period](../../../experiments/expressions/clues/Bound.lean)
suffices after inspecting one period. Mathlib’s `Function.Periodic.map_mod_nat`
reduces each index modulo that period. In general a supplied finite observation cap
without the determination proof is insufficient.

The previous [logical result](../../../experiments/expressions/finite/Bits.lean)
equates the existence of a differing column for every invalid identity
with Markov's principle for bits. [The executable comparison](../../../experiments/expressions/clues/Logic.lean)
keeps that equivalence for the assertion that some finite budget finds
a witness on every invalid input. This statement lives in Prop.
The bounded program runs without such a principle. Existence of a
separating adaptive finite query tree is equivalent to the same principle.
Every tree has a finite bound on the coordinates in its branches, and
a single coordinate is already one such tree. This comparison permits
arbitrary finite branching decisions on bits, without assuming a bound
shared by every candidate observer.

## Replay and accounting

From the repository root in the project shell, run
`bash experiments/expressions/finite/replay.sh`. Save the printed absolute
evidence directory as `base` and run

```sh
bash experiments/expressions/clues/replay.sh "$base"
```

[Five trials](../../../experiments/expressions/clues/TrialScan.lean)
compare the answer at every checkpoint with a fresh search from zero.
The last Boolean reports whether a witness was verified.

| Problem | Additional budgets | Resumed columns | Fresh columns summed | Answer |
| --- | --- | ---: | ---: | --- |
| Two letters against one | 0, 10 | 0 | 0 | Length |
| Earlier example | 0, 17, 1, 50 | 18 | 53 | Column 17 |
| Single pulse at 4096 against silence | 64 blocks of 64 | 4,096 | 133,120 | Unknown |
| Same pair | 65 blocks of 64 | 4,097 | 137,217 | Column 4096 |
| Silence against silence | 65 blocks of 64 | 4,160 | 137,280 | Unknown |

[The charge theorem](../../../experiments/expressions/clues/Charge.lean)
relates the count computed from each result to the recursive comparison
count. For equal lengths k each column maps two lists of k occurrences,
then compares the Boolean lists, possibly stopping at the first different
entry. Repeated letters still contribute repeated reads. Costs of individual
stream calls can vary without bound. Keep both lists and a constant number
of counters or indices between requests. Fresh search also repeats
normalization and length scans. The trial runs both methods and checks the
final witness once.

Given the correct coordinate, direct verification skips all preceding
columns. It builds a seed of k bits and evaluates both trees with the
corresponding finite semigroup. This adds construction and factor lookup
work described in [the model comparison](positive.md). With the wrong
coordinate 16 in the earlier example, direct verification fails. Counting
columns avoids mistaking model construction for the cost of reading bits.
These measurements do not establish a wall-time bound.
