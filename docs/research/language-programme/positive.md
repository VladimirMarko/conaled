# From a failed identity to a finite witness

The [finite agreement theorem](finite.md) compares universal statements.
If every enumerated finite semigroup validates an identity, does every
semigroup validate it? Even given that implication, refuting validity only
refutes universal finite agreement. A negative answer still leaves the
author looking for a particular model.

For #1034 we separated three requests. All alphabets and semigroups here
are small. The finite models supply a covering list and decidable equality.
Assignments are arbitrary functions on the whole alphabet.

| Request | Exact condition proved here |
|---|---|
| For a fixed alphabet, every invalid tree pair has a finite countermodel in Prop | Observable unequal letters **and** splitting unequal nonempty lists at their head |
| The same for every alphabet, or just the alphabet Prop | Existence of one Boolean function classifying negation |
| On streams, every invalid pair has a differing column of bits | Markov's principle for Boolean sequences, in the form below |

A fourth request, checking an actual supplied observation, has executable
code with none of these assumptions.

## Where the disjunction enters

[Positive](../../../experiments/expressions/finite/Positive.lean) proves
`positive_iff`. For letters x and y, `Observable` says x ≠ y implies
there exists a Boolean observation distinguishing them.
`SplitCons` says that from x :: s ≠ y :: t we can conclude x ≠ y **or**
s ≠ t. This asks for a disjunction even when there is no letter equality
test.

* Apply positive separation to two leaves. Equality with the first
  assigned value supplies a Boolean test.
* Next use trees spelling the two nonempty lists. Compare the two assigned
  head values in the separating model. If equal, equal tails would force
  equal folds, so the tails differ. If unequal, the heads differ.
* Conversely, split down the lists until a letter test or a length
  difference suffices. One Boolean observation on **all** letters
  distinguishes the lists. Use the factors of the first observed word
  and a zero element as in #1027. Projection reflects equality at that word.

This is also exactly when every invalid pair admits a successful input
to the producer below. [Search](../../../experiments/expressions/finite/Search.lean)
extracts a position in Prop by comparing bits, given that the observed
words differ and have the same length. Neither this proof nor the
existential model in Prop returns a computable selector.

## Two ways a pair can merge

[Fork](../../../experiments/expressions/finite/Fork.lean) checks a
three-stage interpretation of the critical distinction. Take four letters
l, l′, r, r′. There are two terminal futures. The left one identifies just
l with l′. The right one identifies just r with r′. A letter is represented
by its pair of bits, with a stage-dependent view that forgets the second bit
in the selected group. Equal views remain equal.

At a stage, inequality means remaining distinct in every continuation.
A Boolean observation must respect every identification in those
continuations. Every unequal pair has such an observation at every stage.
At the root use the group bit. At a terminal stage test equality with one
observed letter.

Yet the two words [l,r] and [l′,r′] remain unequal in every continuation.
Neither position stays unequal. No compatible assignment to a fixed set
can distinguish them. Even allowing the target to vary, a root decision
of equality either gives equality now or rules it out in every continuation.
Thus future equality reflects back to the root. The two possible mergers
force the two products to agree there (`no_counter`).

This gives a concrete separation for the stated interpretation of
observations and future equality. Lean's ordinary equality on pairs of
bits would of course be decidable. We have not interpreted all of Lean
in this structure or proved a metatheorem about derivability.

## How much logic?

[Weak](../../../experiments/expressions/finite/Weak.lean) uses the alphabet
Prop. A test distinguishing False from True recognizes ¬P by comparing
the test at P to its value at False. Conversely a single negation
classifier distinguishes unequal letters by classifying the negation of
equality with a fixed letter. It also gives ¬P ∨ ¬¬P. Use that disjunction
on head equality to obtain `SplitCons`. This explains why this one
alphabet already suffices for the result about all alphabets. We do
not extract a uniform Boolean function from a family of disjunctions.

Given positive separation, universal finite agreement implies validity
exactly when equalities of letters are stable under double negation.
Apply the known [joint reflection criterion](../../../experiments/expressions/finite/Principles.lean).
With stable equality, a failure of equality would give a distinguishing
test. Conversely, double negation of equality already implies agreement
of every Boolean test. For Prop this remaining condition is equivalent
to double-negation elimination for all propositions.

## What the author can run

[Extract](../../../experiments/expressions/finite/Extract.lean) takes
two trees and either a length clue or a zero-based position with a
Boolean observer. The length clue checks that the lengths differ and
uses a constant observer. The position clue checks that both positions
exist and their bits differ. On success `produce` returns the observer
and the first observed word. For any such pair of data, even if supplied
independently, `Exhibit.check` evaluates both trees in the indicated
finite model. A true result certifies invalidity. A false result says
only that this exhibit failed. The assignment remains defined on
variables outside both trees.

[Streams](../../../experiments/expressions/finite/Streams.lean) uses
functions from natural numbers to bits as letters. Compare two words
whose first letters are identical and whose second letters pulse at 17
and 19 respectively. Reading bit 17 at position 1 succeeds. The left
observed word is [false,true]. Its covering list has seven entries.
`authored_failure` refutes the [authored finite law](../../../experiments/expressions/finite/finite.forms)
by this assignment. Reading bit 42, looking past the end and requesting
unequal lengths all fail. Checking the same observer with the empty
seed fails too. Against a one-letter word the length clue succeeds.

For n and m leaves, constructing words by appending at each fork costs
the sum of the lengths of left subwords in list construction, quadratic
in the worst shape. After that, a valid position i requires two list
lookups of i + 1 cells, two observer uses and a further n uses to form
the seed. Length needs two length scans and n constant outputs. The
consumer uses n + m observer calls and n + m − 2 multiplications in
the two folds. With a seed of length k the factor enumeration has
1 + (k + 1)(k + 2)/2 entries including repeats and zero. Each projection
can scan the list comparing words of length up to k, and hit products
can append two such words. These counts exclude allocation and sharing
and assume no optimization across calls. Charge the supplied observer
separately. Even one stream bit can be expensive. The descriptor
includes executable code, so a short seed alone does not bound its cost.

### Finding the bit

Deciding equality of arbitrary streams is interconvertible in code with
deciding whether an arbitrary stream is all false (`allZero`, `eqStreams`).
Checking a given position requires neither decision.

[Bits](../../../experiments/expressions/finite/Bits.lean) asks for an
index at which reading the same bit of every letter yields unequal words.
The guarantee for all invalid pairs is equivalent to the following
principle, quantified over all streams b.

> If b is not everywhere false, there exists i with b(i) true.

For necessity use two leaves, one carrying b and one the zero stream.
For sufficiency the stream of column comparisons cannot be everywhere
false. Otherwise extensionality at each letter would give equal words.
This is a statement about coordinate observations. Arbitrary tests of
streams need not come with a coordinate witness.

## Replay

Run `bash experiments/expressions/finite/replay.sh` from the repository
root. The script checks the earlier trial, the six executable outcomes,
and the named axiom reports in the new modules. To repeat the proof
dependency control on Lean 4.35.0, replace both uses of
`exact (Nat.noConfusion len)` in a temporary copy of
[Search](../../../experiments/expressions/finite/Search.lean) with
`simp at len`. This introduced `Classical.choice` into `find_clue` and
`canProduce_iff` in the trial. Direct elimination restored the former
to `propext` alone and the latter to `propext` and `Quot.sound`.
All named results checked by the new guard use at most these two axioms.
The full audit separately allows choice elsewhere in the library.
