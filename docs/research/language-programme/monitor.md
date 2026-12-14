# Can one trace satisfy every monitor?

This was the initial proposal. See the [structural reductions](compactness.md)
and [checked proof in arbitrary RCA₀ models](subsystem.md) for the outcome.
The implementation uses a numerical pairing for formulas and includes
the empty word, with the first bit changing fastest. The sketches below
describe the earlier candidate encoding.

**Candidate for #905.** Over RCA₀, is weak König’s lemma equivalent to
the following compactness principle? Given any sequence of bounded Boolean
trace formulas, if each finite initial segment has a common satisfying
observation window, then one infinite Boolean trace satisfies every
formula at time zero. Each formula has its own horizon.

[Simpson, Definition I.10.1 and Remark I.10.2](https://sgslogic.net/t20/sosoa/chapter1.pdf)
defines WKL₀ as RCA₀ plus the assertion that every infinite subtree of the
full tree of finite bit strings has a path, and explains the separation
from RCA₀. [Patey, Definition 1.1 and Theorem 1.2](https://ludovicpatey.com/media/research/dichotomy-extended.pdf#page=2)
gives both reductions for **sets of propositional formulas**, crediting
Simpson. The argument below adapts that proof to a sequence of monitors.
A derivation in the deep proof calculus remains open.

## Statement and coding

Start with `b = atom id`, `not`, `and` and `next` from
[Temporal.Monitor](../../../SquareKit/Temporal/Monitor.lean). Write
`w(p) = horizon(p) + 1`. The widths are respectively 1, the child's width,
the larger width and the child's width plus one. Let `E(p,s)` evaluate
at zero on a finite word of at least that width. Write `X↾k` for the first
`k` bits of a trace. For every total sequence `F` of valid codes, ask for

```text
H(m) = max ({0} ∪ {w(F(i)) | i < m})

(∀ m ∃ s  (|s| = H(m) ∧ ∀ i < m, E(F(i), s) = 1))
  → ∃ X ⊆ ℕ  ∀ i, E(F(i), X↾w(F(i))) = 1.
```

Code words by length and bits, formulas by finite lists of tagged nodes
with backward child references and the root last. Use a set of pairs for
the graph of `F` and membership in `X` for a true bit. The finite witnesses
are numbers and need no compatibility across `m`. Process nodes in order,
tabulating widths and truth values at offsets where the window fits.
Prove by induction that extending a word preserves each computed entry.
This gives one primitive recursive procedure for all codes. Graph lookup
uses totality and uniqueness of `F`. Use Σ⁰₁ induction for existence of
finite computation records and Δ⁰₁ comprehension for the resulting graphs
and tree, with set parameters. See [Simpson’s overview of §§II.2–3](https://sgslogic.net/t20/sosoa/chapter1.pdf)
and [Patey, p. 2](https://ludovicpatey.com/media/research/dichotomy-extended.pdf#page=2).
Taking the range of `F` as a set would require a separate justification.

## Proposed reductions

* **From WKL.** Keep a word of length `n` if it passes every test `i < n`
  whose width is at most `n`. This finite test gives a prefix-closed tree
  by extension invariance. A witness for `m = n`, truncated or padded with
  zeros to length `n`, supplies a node on level `n`. A path passes test
  `i` by level `max(i+1, w(F(i)))`.
* **To WKL.** Given an infinite prefix-closed tree, enumerate all nonempty
  bit strings in length order, lexicographically within each level. For a
  member emit the tautology `¬(b ∧ ¬b)`. For a nonmember `s` emit the
  negation of the conjunction matching its bits, using `next^j b` for a
  one at position `j` and its negation for a zero. This excludes precisely
  the traces beginning with `s`. Each output requires one tree membership
  query and a finite construction. A tree node of length `H(m)` passes
  the first `m` tests since every excluded word there has length at most
  `H(m)`. Any common trace is a path since every missing nonempty prefix
  was excluded and the root belongs to the tree.

## Scope and controls

The Lean results `Formula.sat_prefix` and `run_complete` relate a single
complete window to `Formula.Sat` on a supplied trace. They motivate the
finite test. The reductions concern existence of a shared trace. To cover
all of `Formula Bool`, represent each `Bool → Bool` atom by its two output
bits and add `untilWithin h p q` with width `h + max(w(p), w(q))`. Search
`k ≤ h` for `q` at offset `k` with `p` at all offsets strictly below `k`.
Check the table semantics against these clauses before extending the claim.

With a common width bound `B`, RCA₀ alone suffices. If every length-`B`
word fails some test, Σ⁰₁ induction collects failure indices for the
finitely many words. One past their maximum contradicts finite
satisfiability after padding the witness to length `B`. Conversely,
allowing unbounded eventuality breaks compactness even with ordinary
infinite traces as finite witnesses. Require some true bit and separately
require a false bit at each position. Every finite group allows a later
true bit, while the whole family forbids it. The Lean theorem
`unbounded_undetermined` gives the related single-window obstruction.

## What a successful proof would leave open

[#910](https://github.com/VladimirMarko/conaled/issues/910) supplied the
structural reductions. An existence proof can establish that the monitors
have a common model without producing an executable trace selector.
[Simpson, Remark I.10.2](https://sgslogic.net/t20/sosoa/chapter1.pdf#page=46)
uses a recursive infinite binary tree with no recursive path. This makes a
useful check on any proposed extraction claim. An algorithm that always
returned a computable satisfying trace for the corresponding computable
tests would also produce a computable path.
