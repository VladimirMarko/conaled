# Direct weaving trial

I started from the frozen intent, with the supplied brief and repository guidance.
I used ordinary Lean 4.35.0 at the brief's 06b9e5a7 baseline, importing only Init.
No planner, generated evidence, library edits, client migrations, checker changes,
budget overrides, external help or other trial drafts. The assigned agent is
Codex based on GPT-6. Precise model revision, effort and resource allocation
were unavailable. One local replay of Trial.lean took 0.578 seconds wall time
including the environment and Lake wrapper. This is a standalone check with
-EhasSorry. Candidate acceptance and exhaustive auditing remain with integration.

## What the author owns

* Count expressions are shallow Lean functions. Projection, constants,
  addition and doubling use Lean terms. Substitutions are functions into the
  old context, so bounds in an extended context require actual Fin witnesses.
  This admits more expressions than an arithmetic grammar and gives no
  inspectable count tree or decision procedure for membership in that grammar.
* The old crossing language has two constructors. I wrote its substitution
  and evaluation by cases. The wedge adds a dependent pair of height and
  body, two nested bounded contexts and an explicit lift keeping both indices.
  Identity, composition and evaluation under substitution each cost a split
  on the body and reduction. Changing the crossing grammar would revisit those
  cases. Adding another client of this grammar costs no new substitution proof.
* Each interpretation shares arithmetic, parity and the dependent function
  space of rows. It supplies one reading of the two possible crossing values.
  A comparison must commute on both values. I wrote the composition proof by
  congruence and transitivity and the whole-cloth proof by function
  extensionality and cases. Lean inferred model and map arguments from
  comparisons, reduced bounds and checked equations. I supplied proofs of the
  primitive laws, using cases for loom and reflexivity for card. The loom reads
  the parity bit directly. The card uses the same punch function as its map.
  These are exact relabellings, with no claim of independent implementations
  of arithmetic or storage. No synthesis beyond ordinary elaboration, tactics
  and decidability for concrete bounds was needed.

## Statement checks and repairs

The general equalities quantify over arbitrary contexts and substitutions.
The result type fixes height and every row width. Wedge.read evaluates the
original body at the given parameters and legal indices by definition.
forward_subst uses composition on source terms. repair_cards uses the two
comparison proofs and both substitution steps on every cell. The order tests
independently reduce the actual source substitutions at input 1, row 2,
column 1. Heights 3 and 4 give sums 6 and 7 and opposite thread, lift and
card decisions. ordered_binders separates the arguments despite the symmetry
of addition. no_rows checks the empty boundary. widths retains the whole
shape after erasure. no_repair_from_size rules out any decoder even for the
one position at constant height 3 by comparing parity with a fixed weft.
It makes no impossibility claim about decoding a single known pattern.

The failed directory keeps three inputs and their diagnostics. First required
unfolding Wedge.read before splitting on the body and explicit bounded
numerals. Second exposed an open variable to decide in a bound. I named
closed Fin witnesses. Third failed to match the expected Boolean equality
on a compound transitivity application. Binding its inferred result before
giving the expected type worked. All repairs kept the intended statements.

Retain this baseline for semantic count expressions and pointwise output
models. Its strongest benefit is that arbitrary admissible parameter maps
preserve the two bounds by construction. It leaves binding and arithmetic to
the host and only changes the interpretation after computing a crossing.
Next test a requirement to inspect and translate an exact arithmetic grammar
into an independently evaluated target. That would expose the missing syntax
and any recurring proofs of arithmetic compatibility.

For standalone replay in the supplied task workspace, run from the repository root.

```sh
q=$(git rev-parse --absolute-git-dir)/conaled/tasks/871-heldout
direnv exec . lake env bash "$q/trial" "$q" direct Trial.lean
```
