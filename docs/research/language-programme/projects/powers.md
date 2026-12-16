# How much associativity does a binary compiler need?

To append the same value many times, keep the ordinary left fold as the
unconditional route. For the [original binary schedule](../addition.md),
prove compatibility with every prefix. A second schedule needs only right
alternativity. Both are library choices.

## Four admission criteria

Write Rᵥ(a) = a · v and pᵢ = Rᵥⁱ(v). Thus p₀ is v. The last two rows
quantify over every initial a, including unreachable states of a particular
client. Each equation below is necessary and sufficient for its row.

| Agreement for every count and base v | Equation |
|---|---|
| Compute an isolated power with the original binary code | pᵢ · pᵢ = p₂ᵢ₊₁ |
| Allow every bracketing of copies of v | pᵢ · pⱼ = pᵢ₊ⱼ₊₁ |
| Append the original binary power to a | a · pᵢ = Rᵥⁱ⁺¹(a) |
| Apply low bits to a and square the base | (a · v) · v = a · (v · v) |

The [library](../../../../SquareKit/RightPowers.lean) relates the second
criterion to associativity on each singly generated subalgebra and to
Mathlib's `PNatPowAssoc` with the indicated positive powers. For every
bracketing, induction with the seed and multiplication rules of `Generated`
adds positive exponents. Conversely both sides of that equation are
bracketings of the same number of copies.

The [schedule proofs](../../../../experiments/expressions/powers/Strategy.lean)
use the existing term constructors. Even exponents force the diagonal law.
Could prefix application hide errors in the block? Correctness on smaller
counts identifies each smaller power. Applying it to itself identifies
its square, and the odd case appends once. This proves `exact_law` without
cancellation. For `act`, count two forces right alternativity. Conversely
one right multiplication by the square performs two steps. Handle the low
bit on the prefix and recur on half the count using a let-bound square.

## Finite admission

For N elements with decidable equality use `(admitted_iff f).mp (by decide)`
on a concrete table as in [`loose_prefix`](../../../../Examples/PowerActions.lean).
For the second route use `by unfold Alternative; decide` as in `cycle_alt`.
Supply the proof to `install_fast` or `install_bits`. Both compile the
same nested source with arbitrary saved stack tails. The general `install`
accepts a body equation for just one selected count.

* `check_prefix` tests (a · pⱼ) · v = a · pⱼ₊₁ for j below N. Every later
  pⱼ has an earlier representative by repetition in the orbit. Induct on j
  starting with a · v.
* `check_powers` restricts a to that orbit. `check_squares` only needs
  one orbit index because equal positions stay equal under every further
  shift. Replace each copy of the index in 2i + 1 separately.
* The respective ceilings are N³, N³ and N² equalities. Right alternativity
  takes N². With constant cost table operations, recomputing iterates from
  scratch can cost another factor N for the first three. These counts
  exclude elaboration and table construction.

The operation `loose` admits the original schedule despite failing
associativity. `orbit` has associative powers but fails right alternativity.
The opposite holds for `marked`. Even both together fail to imply prefix
compatibility on `cycle`. And `splitPower` passes every isolated binary
computation despite disagreeing on another bracketing of the third power.

## Replay

Run `bash experiments/expressions/powers/replay.sh` from the repository root.
This includes the original route and its `tick` counterexample, which also
fails the new admission test. On `cycle`, count two works for all prefixes
on the original route. With prefix 3 and value 1, count three returns 0
instead of 3. The low-bit schedule returns 3. Both retain the saved 2.

[Call accounting](../../../../experiments/expressions/powers/Charge.lean)
gives equal primitive counts for both binary schedules at every positive
nested count. The repeated base is a slot. Duplicating an arbitrary
expression in the initial square could cost more. The emitted stack
instruction counts below include wiring at empty tail, even where the
original rewrite is unsound.

| Count | Ordinary | Original binary | Low bits |
|---:|---:|---:|---:|
| 2 | 173 | 153 | 157 |
| 3 | 299 | 242 | 251 |
| 16 | 5213 | 1837 | 1965 |
| 31 | 18443 | 4648 | 5206 |

Keep the original schedule where justified. The weaker law expands the
set of targets and can cost additional stack instructions. No optimality
across schedules or native runtime advantage follows.
