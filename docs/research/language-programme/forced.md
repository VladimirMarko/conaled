# Which outputs must be related?

Suppose an author wants two interpretations to accept every pair of
equal inputs. In [turn](../../../experiments/interpretations/Turn.lean)
the program sends (0,1) to 3 in basic and to 1 in changed. Exact output
agreement is impossible. **The least compatible relation here is
parity.** The two interpretations force all eight same-parity pairs
and no others. An author requiring exact agreement must reject this
suggestion.

## Replay

Run from the project root in the project shell. The standalone
[proofs](../../../experiments/interpretations/Forced.lean) import
the checked original job and its link to the file.

```bash
lake build Examples.ForcedControls
scratch=$(mktemp -d)
cp experiments/interpretations/{Turn.lean,Forced.lean,turn.maps} "$scratch/"
lake env bash -c '
  set -eu
  cd "$1"
  export LEAN_PATH=$PWD:$LEAN_PATH
  lean -EhasSorry -j1 -o Turn.olean ./Turn.lean
  lean -EhasSorry -j1 -o Forced.olean ./Forced.lean
' _ "$scratch"
```

The mathematical interface is in
[`Translation.Completion`](../../../Examples/ForcedPairs.lean).
Given destinations l and r and a finite set s of required pairs,
`forced l r s` is the least arbitrary comparison. To request a
comparison by equality of labels use
[`labeled l r s`](../../../Examples/ForcedLabels.lean).
Both are suggestions. Before accepting, check
`propose l r s kind ⊆ allowed`, where allowed is the author's upper
bound. The theorem `feasible` says this test succeeds exactly when
a compatible comparison of the requested kind exists between those
bounds. This is a library operation. No reader changes an author's
observation.

To inspect the computed labels for turn after replay,

```bash
lake env bash -c 'export LEAN_PATH=$1:$LEAN_PATH; lean --stdin' _ "$scratch" <<'LEAN'
import Forced
open TurnTrial SquareKit.FiniteTheory.Translation.Completion
def required := labeled (dest basic) (dest changed) sameInputs
#eval (List.ofFn (leftLabels required), List.ofFn (rightLabels required))
LEAN
```

The output lists are both `[0,1,0,1]`. The
[comparison CLI](comparison.md#replay) accepts these as explicit
labels. With the same first interpretation except for sending start
to mix(seed,seed) on one side, the [fork](../../../experiments/interpretations/Forced.lean)
has a different answer depending on the common model. Basic still
forces parity. Changed permits exact equality. This fork uses typed
images directly. Its result makes no claim about parsing a modified
file.

## Why this is the least comparison

1. [Finite generation](../../../SquareKit/FiniteGeneration.lean) starts
   from the required pairs. Apply each operation to every tuple drawn
   from the current set and add its outputs. For a constant there is one
   empty tuple, even at the empty set. An unchanged round proves closure.
   Every other round consumes at least one missing element. Thus the
   number of initially missing cells bounds the rounds needed to reach
   a closed set. Every closed superset contains each intermediate set.
2. [Apply both interpretations](../../../Examples/ForcedPairs.lean)
   to each operation using the same tuple of pairs. This is the
   [primitive compatibility condition](comparison.md) and therefore
   equivalent to comparison for all open compiled terms. Inputs on the
   two sides need not be equal. The carriers need not have the same size.
   This closure has no reflexivity or equivalence requirement. A
   [single-algebra congruence](../../../SquareKit/Lawvere/Congruences.lean)
   would impose additional laws and use one carrier.
3. `forced_iff` proves a stronger explanation. A pair belongs exactly
   when one common base-valued source term produces it in some context
   with environments related by the **initial** pairs. Both compiled
   executions work with any stack tails and return those tails unchanged.
   For existence, put every seed in a variable in one environment.
   Results obtainable there contain the seeds and are closed under
   the operations. Conversely, the generated relation compares all terms
   and contains the seed environments. The context may be empty or have
   more than two variables.
4. Membership also has an independent replay format using the existing
   [finitary trees](../../../SquareKit/FinitaryTerm.lean). Leaves must
   be required pairs. In turn, one application of the binary operation
   to (0,0) and (1,1) gives (3,1). The supplied tree and
   `unavoidable_output` certify this obstruction for **every** compatible
   extension. The procedure computes the whole relation. It proves that
   a tree exists for each member but does not print the trees automatically.

## When labels impose extra obligations

Equality of left and right labels forces a fourth corner whenever
three corners of a rectangle are present. Conversely, with that law,
each nonempty row can use its least column as its label. A column
uses the least column sharing a row with it. For a related pair these
neighborhoods coincide. If two minima agree, the three known corners
give the desired pair. Empty rows and columns receive two different
fresh labels.

The label algorithm adds a ternary operation completing these corners.
It runs to joint closure with the ordinary operations. `same_completion`
says both algorithms agree exactly when the first result already has
the rectangle property. A corner step need not describe a program.

The [controls](../../../Examples/ForcedControls.lean) use an empty
vocabulary on two two-element carriers. Requiring (0,0), (1,0) and
(1,1) is compatible as given. No common program produces (0,1) from
those inputs. Labels force it. Forbidding it therefore rules out every
label solution, although [overlapping groups](../../../Examples/OverlapGrid.lean)
can still express the arbitrary relation. Other checks exercise a
many-to-many solution, a missing right input at different sizes, empty
coverage and a constant that forces a pair without any seeds.

## Cost and limits

For turn the first round already yields parity, and the second confirms
stability. The two rounds range over 4² + 1 and 8² + 1 argument tuples,
respectively, before removing duplicate outputs. In contrast the
explicit parity check in `explicit` quantifies over four independent
four-element arguments for the binary symbol. Its premises select 8²
related tuples. It checks sufficiency and needs no growing set. The
closure additionally proves necessity relative to the seeds. These
counts describe the search spaces, not wall times or reduction costs.
The label algorithm also ranges over triples. For a known rectangular
answer `recovered` avoids that computation with `same_completion`.

Compatibility alone guarantees neither coverage nor a preferred
presentation of explanations. Supply the actual required pairs and
check coverage separately. A useful next experiment would extract
small trees from search, distinguish corner steps visibly, and replay
only the disputed pairs against the original inputs.
