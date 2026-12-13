# Can a new author extend the language after a freeze?

**Keep display lifting as a library facility. Keep ordinary proof
functions as the first approach to preservation.** A fresh author
used the frozen interfaces to bind a row and a column, move a draft
under substitution and derive an interpretation change. The host
still supplied the family of rows. The search rules cost more to
write than the proof they suggested.

A separate result emerged from comparing implementations. For this
grammar, the first two crossings of each row determine the rest.
The position of each hole remains part of the meaning. Sampling
is optional and has a proof obligation.

## Replay

From the repository development shell at the project root, run

```sh
lake build SquareKit.FirstOrderDisplay SquareKit.FirstOrder Mathlib.Logic.Function.Basic
lake env bash experiments/held-out-language/replay.sh
```

The [driver](../../../experiments/held-out-language/replay.sh) prints
a new directory containing all standalone Lean inputs and logs. It
copies the two other authors' files as Direct.lean and Contract.lean
so that all three can be imported together. It builds the editable
proofs before compiling search and checks the expected failure of
[Whole](../../../experiments/held-out-language/author/probes/Whole.lean.fail).
It then compares the suggestion with the proof line. For an independent
edit set `out` to the printed directory, change Replay.lean there and run

```sh
lake env bash -c 'cd "$1" && LEAN_PATH="$PWD:$LEAN_PATH" lean -EhasSorry Replay.lean' _ "$out"
```

Replay imports only the assisted author's Trial.lean. Inspect the two
substitution orders in the printed directory with

```sh
lake env bash -c 'cd "$1" && LEAN_PATH="$PWD:$LEAN_PATH" lean -EhasSorry --stdin' _ "$out" <<'LEAN'
import Comparison
open Weaving Weaving.Compiled
def rows (d : Wedge.Draft Bool) :=
  List.ofFn fun i : Fin d.1 => List.ofFn (d.2 i)
#eval rows (weave forward (point 1))
#eval rows (weave reverse (point 1))
#print axioms weave_eq
LEAN
```

For a lift use 1 and for no lift use 0. Rows are separated by slashes.

| Substitution into x at input 1 | Height | All rows | Row 2 column 1 |
|---|---:|---|---|
| Replace by successor, then double the free variable | 3 | 0 / 10 / 010 | Warp, lift, hole |
| Replace by double, then increment the free variable | 4 | 1 / 01 / 101 / 0101 | Weft, no lift, solid |

## Who chose what?

For [#871](https://github.com/VladimirMarko/conaled/issues/871), we froze
the [brief](../../../experiments/held-out-language/brief.md) and all
facilities at [06b9e5a7](https://github.com/VladimirMarko/conaled/commit/06b9e5a77744e060b62ce7291767a5477e8460bb)
after the [display](guarded-choices.md) and [proof recovery](inference.md)
experiments. A fresh author chose triangular weaving drafts and
recorded the [intent](../../../experiments/held-out-language/intent.md)
before coding. They had read the beginning of the display interface.
Their search found no prior weaving example. The other authors then
received that same intent and the shared brief. Each received one
assignment. They reported no access to one another's drafts. This
tests a newly proposed extension in an unfamiliar domain, with a shared
repository and possible shared training.

All three used separate Codex contexts, repository documentation and
the pinned Lean 4.35.0 shell. There was no extra coaching or assigned
resource cap. Exact model revisions, efforts, runtime configurations,
memory and individual resource budgets were unavailable. The initial
reports retain trial filenames, private log references and local commands.
Use the replay above in a new checkout. The only change to the passing
trial sources was capitalizing the predicate `Obligation` in Search.lean.
The reports describe incidental failed probes. We retain the source
for the failed attempt to use a section directly as a whole family.

### Assisted extension

The [author](../../../experiments/held-out-language/author/report.md)
supplied [arithmetic and a wedge constructor](../../../experiments/held-out-language/author/Trial.lean).
A wedge has a height in an earlier context and a count in the context
extended by row i below that height and column j below i + 1. A crossing
is the parity of a count. Literals 0 and 1 realize constant crossings.
The syntax carries the two slots. The display determines which values
can legally be used to read them. The type of the entire result is a
Lean dependent pair with a function of two bounded arguments.

Two applications of display lifting keep the local variables in order.
The author proves identity, composition and evaluation under substitution
using the existing first-order laws. Equality of the height and equality
at each legal cell give equality of the entire dependent result.
Each interpretation supplies a reading of the two possible parities.
Each comparison supplies one pointwise law. Congruence and transitivity
give composition. The two primitive laws for raising the warp and
punching a hole then imply the changed draft comparison. All three
authors separately tested the two slots asymmetrically. The repair
sum alone could not detect their exchange.

The author supplied the [six proof roles](../../../experiments/held-out-language/author/Search.lean),
templates, intended propositions and validity proof. Omitting the punch
law leaves that exact role open. The completed inventory derives a
theorem from `Answer.closed`. Lean separately checks the [printed term,
reordered argument and direct application](../../../experiments/held-out-language/author/Replay.lean).
Implicit arguments and conversions use Lean. The roles and decomposition
came from the author. Reordering the change of environment and the
comparison still gives the card decision. The direct proof calls the
composed law in one expression. Neither route needs a new checker rule.

### Direct solution

The [direct author](../../../experiments/held-out-language/direct/report.md)
used [functions as counts](../../../experiments/held-out-language/direct/Trial.lean)
and nested dependent pairs for the local positions. Lifting keeps both
coordinates by construction. Substitution laws split on two cases,
constant and even. This admits arbitrary count functions and offers no
syntax for inspecting their arithmetic. Its shorter proof is a good
choice for semantic clients. It does not carry the same obligations as
the typed syntax, which supports translation to a separate interpreter.

### A stronger challenge

The [third author](../../../experiments/held-out-language/contract/report.md)
kept [syntax for the two new coordinates](../../../experiments/held-out-language/contract/Trial.lean).
Erasing every choice preserves widths. Even keeping the first crossing
of every row loses information. Removing j from the repair count leaves
all first crossings fixed but changes the repair decision. Keeping the
first two wherever they exist suffices for this grammar. By induction
on counts, replacing j by j modulo 2 preserves parity. This reconstruction
also commutes with substitution. The unrestricted draft testing whether
j equals 2 has the same samples as a constant false draft at height 3.
No such reconstruction works for arbitrary drafts.

## After comparing the reports

The three implementations shared natural arithmetic and used pointwise
interpretations. The coordinator added a [compiler comparison](../../../experiments/held-out-language/Comparison.lean)
after the trials. It uses the [relational compiler](../../../SquareKit/FirstOrder.lean)
with a Boolean meaning for a natural number, true exactly when even.
Addition becomes equality of the bits. Taking parity preserves the bit.
Proving three primitive cases gives correctness on the whole first-order
grammar, including lets and products. Thus replacing a column by its
remainder gives the same compiler input. `weave_eq` recovers every
legal cell of every assisted wedge from the challenger's two-column
interface. The result survives substitution and conversion to punched
cards. Heights still use the original arithmetic. Inputs 0 and 2 have
equal bits and distinct heights, ruling out a bit-only height decoder.

`compare_readings` compares all three drafts for the common repair
expression at **every** natural input. `changed_readings` compares
both orders with the direct author for all inputs. These equalities do
not assert equivalence of the three languages. The new implementation
is a function of a row and a sampled column. Nothing forces it to store
or evaluate a crossing just once.

## Cost and limits

One coordinator run with built imports and `-j1` gave the following Lean
profiler counters. Elaboration and checking can overlap. These samples
exclude imports, author time and the shared acceptance audit.

| File | Lines in initial trial | Elaboration (ms) | Type checking (ms) |
|---|---:|---:|---:|
| Assisted extension | 210 | 225 | 95 |
| Direct solution | 149 | 48.2 | 10.1 |
| Contract challenge | 223 | 53.2 | 18.2 |
| User rules and validity | 58 | 39.5 | 17.9 |
| Edited and direct replay | 48 | 12.8 | 22.2 |
| Later compiler comparison | — | 71.1 | 37.8 |

The direct route avoided arithmetic syntax. It still needed explicit
bounded positions and a proof per crossing constructor. The assisted
author repaired an ambiguous role name, a dependent numeral and a
bound proof. The others also encountered dependent bound elaboration.
No existing client changed. Lean supplied dependent functions,
inductives, equality, tactic execution, the evaluator for rules and
kernel checking. The trial leaves open whether those facilities can be
implemented inside the first-order language. The rejected section observation
shows a type mismatch only. A coded family remains possible.

Keep the semantics as all legal crossings. Test forming varying results
as a library construction in [#922](https://github.com/VladimirMarko/conaled/issues/922).
Independently, [#923](https://github.com/VladimirMarko/conaled/issues/923)
tests materialization, costs and fallback for an extended grammar.
This trial supplies no reason to require compiler hints or to build
these particular notions of model and interpretation into a kernel.
