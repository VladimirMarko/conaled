# Contract challenge

Retain whole-draft observation at every legal position. Add a row-only
and a column-only check to the repair example. The sum x + i + j hides a
swap of the local arguments. In `Trial.lean`, `distinguish_slots` uses
row 2 and column 1 after substitution and gets opposite decisions.
`forward_result` and `backward_result` check heights 3 and 4, sums 6 and
7, lift and no lift, hole and solid through the composed comparison.

## What can be discarded?

* A planner can keep every width and the correct first lift of every row.
  Omitting the column from the repair count gives the same plan for
  every input (`plan_eq`). At height 3 the chosen crossing becomes weft.
  `not_selected_factorsThrough_schedule` uses Mathlib's
  `Function.FactorsThrough` to refute even constancy of the chosen lift
  on equal plans. `no_size_decoder` rules out any uniform function of
  the widths. These are source expressions at the same input. A decoder
  told which expression was used has extra information.
* Keep the first two columns where available and just one in the first
  row. `Count.eval_mod_two` proves that reducing the column modulo two
  preserves parity by induction on the body. `Wedge.expand_sample_read`
  recovers every crossing at every height for any reading of the Boolean,
  `Wedge.expand_sample_subst` covers changed parameters, and
  `agree_of_sample_eq` lifts sampled agreement at a common height function
  to full equality. `sample_distinguishes` and `repair_last` check the
  collision is resolved and a discarded cell computes correctly.
  `empty_unique` covers height zero. No storage or runtime bound follows.
* A crossing that tests whether the column is two agrees with constant
  false on every sampled cell of height 3. `no_general_decoder` refutes
  recovery on unrestricted drafts. Keep the sampling result scoped to the
  supported grammar. Next test a new crossing for which periodicity must
  be supplied or rejected before reusing this representation.

## Scope and replay

This is a contract test in ordinary Lean. `Count` retains row and column
syntax and admits any host count from the previous context. Heights and
substitutions are host functions. Bounded contexts can use dependent pairs,
and `Draft` enforces both local bounds at observation. No raw substitution
checker, general derivation language or new engine was tested here.
`SquareKit/FirstOrderDisplay.lean` supplies finite choices. This test needs
a varying family of all crossings. No failed attempt to use that facility
or impossibility claim is implied.

I wrote the grammar, substitutions, parity and recovery arguments,
comparisons and concrete tests. Lean inferred implicit types, simplified
inductive cases, and checked finite bounds by decision and examples by
reduction. For later use, `Wedge.preserve_comp` needs the two Boolean
compatibilities. `Wedge.cards` supplies them once. The readings share
count evaluation. No recipe search, shared edits, client migrations,
new primitive or budget adjustment. No evidence of automation inside
the experimental language from this test alone.

From the repository root at 06b9e5a77744e060b62ce7291767a5477e8460bb,
with the trial directory in q, repeat
`direnv exec . lake env bash "$q/trial" "$q" contract Trial.lean`.
Alternatively run `direnv exec . lake env lean -EhasSorry PATH/Trial.lean`
with the actual source location. The 223-line final source passed in
0.808 s wall including shell setup (one local run, `run5`). A separate
replay printed axiom dependencies for all 24 named theorems, limited
to propext and Quot.sound (`axioms.log`). No integrated build or
exhaustive project audit. Lean 4.35.0 as pinned. Model revision, effort,
resource allocation and memory measurements unavailable. Prior exposure
limited to assignment context, brief, intent and local project guidance
and sources. No other trial drafts or author assistance.

Failed source and diagnostics are paired in `failures/`. Fin literals at
an opaque height required explicit bounds (`FinLiteral`). Inferring a
schedule's result kept a spurious dependence on the body, also blocking
a closed decision (`FixedHeight`). Reverting the body demanded decidability
of a universal proposition (`Revert`). Naming `atThree` with fixed height
and typing the schedule removed that dependence. These were elaboration
issues. The negative mathematical results above are checked theorems.
