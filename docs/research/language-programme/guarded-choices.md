# How far do first-order contexts take dependent binding?

For [#870](https://github.com/VladimirMarko/conaled/issues/870), **keep the
existing first-order compiler and expose both ways of building context
maps**. A new variable ranges over the naturals below a bound computed
from the earlier variables. The bound and the selected term compile.
Lean checks that every admitted environment gives a legal selection.
This covers any finite number of these extensions over one natural
input. It leaves arbitrary families and general dependent functions open.

## A third guard that really needs both choices

[Settings](../../../experiments/interpretations/Settings.lean) interprets
the [two-stage example](../../../Examples/NestedSetting.lean) by guard
lists and two named Boolean fields. A positive input permits the first
left choice. Only that choice permits the second left choice. Consequently
a third guard requiring both would merely test the second bit.

Use agreement instead. At input 1 all three rows below are legal. The
first two hold the second choice fixed. The last two hold the first fixed.

| First | Second | Third left allowed |
|---|---|---|
| Right | Right | Yes |
| Left | Right | No |
| Left | Left | Yes |

The [checked extension](../../../Examples/GuardedChoices.lean) starts
with this predicate on the old nested setting. It rules out factoring
the predicate through the input and either one of the two choices.
The previous guard lists only support positive tests conjoined with
reads of earlier bits. That cannot express this truth table. Turning
a bit on can never invalidate a passing conjunction. The
[flag experiment's](../../../Examples/FlagPacket.lean) existing
zero, successor and zero test with two branches suffice.

Encode a right choice by 0 and a left choice by 1. A bound of 1
admits only right and 2 admits both. `legal` and `all_points` relate
the first two stages in both directions to the original nested model.
`admit_third` checks the new bound on every such point. `stage4`
adds a choice guarded by the third one. The extension operation is
unchanged. `old_payload` retains the original fiber and element,
including points other than the default selection.

## Compare the presentations

The [display library](../../../SquareKit/FirstOrderDisplay.lean) takes
the [first-order substitution laws](contexts.md) as its starting point.
An unrestricted variable supplies the input. Each later variable has
a finite range. A zero bound yields an empty fiber. A section must
supply a term and a proof that its value is below its bound at every
admitted point. Pairing with that section extends a context map.

| Presentation | Author supplies | Checks and computation |
|---|---|---|
| Fixed host setting | Two named fields, their admission proofs, encode and decode, a predicate on the pair for stage three | Direct host reduction. A third stored bit needs a new point type or another nested total space. |
| Scoped syntax | A variable assignment and one proof that the resulting environment is legal | `raw_selected` calculates all three slots together. The type rules out missing positions. The validity proof may have to inspect every slot. |
| Combinators | Identity and two successive sections with their local bounds | Pairing derives map validity. `pickFirst` and `pickSecond` each check a bound with two cases. Projection recovers older variables and the last section. |

In the [substitution client](../../../Examples/ChoiceSubstitution.lean)
`same_maps` equates the explicit assignment and the paired one on syntax.
`recovers` therefore checks both against the host selection for every
admitted base change. The combinators build first-order syntax directly.
The comparison has no second abstract syntax tree or independent evaluator.

* `Map.drop_pair`, `last_pair` and `pair_unique` give both projections and
  reconstruction. `Map.lift_pair` derives lifting by weakening the earlier
  map and pairing it with the new variable. This follows the
  [guarded comprehension recipe](../../../SquareKit/Internal/DependentJudgments/DerivedReindexing.lean).
  Here a bound is an executable term and admission is a host predicate.
  We do not translate arbitrary guarded judgments or identify expressions
  merely because they agree in one model.
* Identity, composition and lift use propositional equality of maps,
  by equality of the underlying substitutions and proof irrelevance.
  Interpretation respects identity and composition on points. For
  dependent terms we compare the entire pair of bound and finite
  element using `observe_reindex`, `observe_ident` and `observe_comp`.
  This avoids assuming definitional equality of reindexed types.
* `ofRenaming` requires legality even when the simple types match.
  `reject_swap` shows why. Swapping (1, 0) gives the illegal (0, 1).
  The address resolver rejects every index past the last variable.
  Its diagnostic is just `none`. Proof failures still use Lean diagnostics.
* `under_choice` lifts through a third choice unused by the payload.
  At input 2, choosing 0 leaves the selected 6 unchanged. Accidental
  capture would return 0. `independent_replay` lifts through the payload
  itself for the [#902 example](selection.md) and keeps every supplied
  value. For the original successor-after-doubling input, `originalValue`
  takes the actual selection in the forward fiber of size 2k + 3 into
  the independent fiber of size 2k + 4. The number stays 2k + 2.
  `original_recovery` uses the earlier typed substitution via
  `IndependentPacket.specialized`, the exact target quotation and the
  executable replay to recover #901 for every input k. This is a
  specialization of the existing native derivation, with no general
  translation of display maps into native typing proofs.
* The represented language computes arithmetic, guards, bounds and values.
  The library in Lean defines context extension, substitution, pairing,
  admission proofs and comparison with the host. Lean still supplies
  binding for those definitions, induction, equality and elaboration.
  The object language cannot yet author its own substitution traversal.

## Replay and decision

Run `lake build Examples.ChoiceSubstitution`, then pass this to
`lake env lean --stdin` in the project shell.

```lean
import Examples.ChoiceSubstitution
open SquareKit.GuardedChoices
#eval run forward 2
#eval run reverse 2
#print axioms FirstOrderCompiler.Display.Map.lift_pair
#print axioms FirstOrderCompiler.Display.Section.observe_weaken
#print axioms admit_third
#print axioms recovers
#print axioms independent_replay
```

The stack returns (7, 6) for successor after doubling at 2 and (8, 7)
in reverse order. The first number is the fiber size. `distinct`
checks the selected values differ at every input. `run_fields` covers
every section using the flag vocabulary, preserving an arbitrary stack
tail. The five axiom queries report `propext` and `Quot.sound`, with
`Classical.choice` also present for the third guard comparison.

Single profiler samples in milliseconds on Lean 4.35.0, with previously
built imports and `-j1 -Dprofiler=true -Dprofiler.threshold=0`. Run
`lake env lean` with these flags on each source. For Settings use its
[temporary import directory](../author-defined-interpretations.md).

| Source | Elaboration | Type checking |
|---|---:|---:|
| Settings, earlier two-stage baseline | 50.7 | 19.3 |
| FirstOrderDisplay, shared library | 119 | 36.7 |
| GuardedChoices, host comparison and extensions | 49.2 | 142 |
| ChoiceSubstitution, including native specialization | 677 | 223 |

The samples cover different obligations. They cannot rank the encodings
by speed. The [same-statement comparison](../dependent-elaboration-cases.md#computing-the-entire-stack-program-during-proof-checking)
isolates one source of recurring proof cost.

Prefer pairing for local admission and the explicit map when all images
come from an already verified computation. No extra compiler primitive
was needed. Next let authors write a named extension and obtain its
bounds and variable positions without hand-writing Lean indices. Test
a missing dependency and a noncanonical inhabitant before proposing a
new semantic feature.
