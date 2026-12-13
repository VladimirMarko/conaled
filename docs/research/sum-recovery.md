# Changing the base of a classified dependent sum

For [#850](https://github.com/VladimirMarko/conaled/issues/850), reuse the
representable code law and the original recovery witness. Keep two ways of
moving the witness. In the native models restrict an isomorphism of families.
In the mixed model paste pullback squares. A single rule for decoding the
carrier cannot determine how to move the selected operation.

## What a caller supplies

[Native](../../experiments/sum-recovery/Native.lean) takes a lawful local
family A over Γ and B over its extension. The original De Morgan code uses
`A.sigma B`. The Cartesian code builds the selected sequential operation
from both local fillers through their global extensions, then restricts it
to represented tests. The contexts and fibers are small at u. Codes live
one level up. Neither construction asks for a code equality between models.

The caller gives a substitution σ into Γ. The comparison goes **from**
decoding the moved code **to** restricting the original sum. Its components
are the original comparison at the image element. This is why both the
first component and the dependent second component reduce in `both`.
The identity and pasted isomorphisms compute by reflexivity. For a second
substitution τ, the shared `System.code_reindex_comp` gives the code in
the order raised τ, raised σ, original code.

For a box over p the remaining goal is equality of whole output terms.
Rewrite the decoder's local filling by `decodedLocalFilling_reindex`.
The original `decodeCodeIso_fill` then applies at p followed by σ.
Replaying the two steps costs one rewrite and one application in each
model. The base of a De Morgan box is fixed at false. Cartesian callers
also supply a cap term. Replacing these two short proofs with a law
taking the changed filler equation as an input would move the only
substantive goal back to the author.

* In the fixed-cap model, doubling then incrementing sends 2 to 5.
  Reversing them gives 6. The recovered fiber on the true branch has
  seven or eight elements respectively. The two equivalences use the
  actual decoder maps. Cardinality separates the branch types.
* In `CartesianTrial.replay` the original chosen sum, the two swaps and
  the box determine the map back into the decoder and the comparison
  forward. The swaps act differently on the cap. The existing
  [face tests](../../Examples/SharedSigmaFilling.lean) check properness
  and inhabitation. `restored` identifies the chosen operation with the
  existing example, and `selected_cap` returns the dependent pair at the
  cap. The replay checks the whole section.

## Mixed operations

[Mixed](../../experiments/sum-recovery/Mixed.lean) uses displays in
`Ordinary.{u}`. The generic classifier specializes this to u+1 with
small fibers at u. The caller supplies a local code for the sum of
the chosen operations. Its existing recovery obligation has already
been proved. The [constructor](../../SquareKit/Internal/Cubical/SmoothConstructorCode.lean)
obtains it by classifying the local sum over the two universal displays.
For concrete small displays the [existing caller](../../Examples/SmoothConstructorCode.lean)
derives the two component squares and both projection equations by
classifying the inputs. This step needs the smallness and operations of
both inputs. No search for a patch is involved.

The direct proof `changed` pastes the two component squares vertically
and the decoder square horizontally. Pulling a composite agrees with
pulling twice, separately for composition and patching. Equality of the
component operations removes the intermediate pullback. Attempting to
eliminate the equality directly at the constructed sum failed because
both endpoints were compound. Destructing two arbitrary records first
makes the comparison independent of their construction.

The same goal in `using_pre` takes the two projections of `code.pre`.
Prefer this existing proof. `twice` computes the actual classifying map
and its base map, then identifies both operations with pullback along
the pasted input. The patch equality includes its inverse path. The
identity laws come from the two primitive pullback identities. The
`#check` calls specialize the rules to `sigmaLocal` and display the two
remaining squares per change. Metavariables in that display stand for
the caller's contexts and arrows. The quantified theorems check the
result for every pair of such squares.

The mixed composition returns a far end. A stage operation is additional
data. `distinct_at_empty` reads different operations over the same
projection. The [endpoint test](../../experiments/interpretations/Replay.lean)
exhibits equal endpoint terms and unequal interiors. Keep the native
fillers and the local patch in the statements that promise them.
The restricted decoder obstruction in [#688](https://github.com/VladimirMarko/conaled/issues/688)
still applies. This comparison neither enlarges admission nor chooses a
map between intervals.

## Cost and decision

Run from the repository root with the pinned toolchain.

```sh
direnv exec . lake build Examples.SharedSigmaFilling Examples.CartesianSmallFamilyClassification SquareKit.Internal.Cubical.SmallFamilySubstitution Examples.SmoothConstructorCode Examples.SmoothIndexedTree
for name in Native Mixed; do
  direnv exec . lake env lean -EhasSorry -j1 -Dprofiler=true -Dprofiler.threshold=0 "experiments/sum-recovery/$name.lean"
done
```

Single Lean profiler samples in milliseconds, with import time excluded
and a concurrent integrated build. The type checking category includes
kernel checking. The categories can overlap.

| File or prefix | Elaboration | Type checking |
|---|---:|---:|
| Native | 951 | 1230 |
| Mixed | 80.7 | 10.8 |
| Mixed through changed | 28.3 | 4.33 |
| Mixed with using_pre alone | 24.7 | 2.8 |

For the last two runs keep the same imports and variables. Close
`MixedTrial` after the indicated proof, omitting `operations_eq` and
`changed` in the last run. These small differences do not establish a
speedup. The direct version needs the extra record comparison. The
existing helper eliminates it. Retain the latter and expose its
expansion to authors. Keep the native compatibility proofs local.
Defer a common operation interface until a further client would remove
duplicated mathematical work. No changes to transparency or resource
budgets were needed.
