# Which stream observations survive a change of setting?

Run `bash experiments/expressions/transport/replay.sh` from the repository
root. The last check tries to supply a finite comparison where the proof needs
all coordinates. Inspect `bad.log` in the printed evidence directory.

[Observe.forms](../../../../experiments/expressions/transport/Observe.forms)
uses the low bit of the first counter from [Twin](codata.md). The state
still advances once at each tick. Starting from zero the bits are
`0 0 1 1 0 0 1 1 …`. The project describes the same coalgebra as
[OrdinaryRoute](../../../../experiments/expressions/transport/OrdinaryRoute.lean)
by definitional equality. The two settings have the following guarantees.

| Setting | Forward unfolding | Every finite power | Final mapped stream |
| --- | --- | --- | --- |
| Two inputs indexed by Bool | Yes | Yes | Yes |
| Constant sheaf on Cantor space | Yes | Yes | No |

## The author's obligation

In [Lift](../../../../experiments/expressions/transport/Lift.lean) take a
functor F from small types to a category with binary products and a chosen
countable power of F B. We send each output and successor map through F
separately and pair the results in the target. This needs no binary product
preservation. For any index I with the corresponding target power,
`comparePower` takes F of an I-indexed family to a family in the target.
Its i-th projection is F of evaluation at i.

For I = Nat this map respects head and tail. Given a solution of the
source equations, `forward` maps its coordinate function to a coalgebra
morphism. Composing with the comparison yields the target unfold by
uniqueness in [ProductStreams](../../../../SquareKit/ProductStreams.lean).
This determines all observations even if the comparison has no inverse.

The stronger claim concerns the image of the **whole** source stream object.
It is final exactly when this particular comparison is invertible. The
two directions of `transfers` use finality on both sides to identify the
comparison, or transport target finality back along its inverse.
`Power`, `Commutes` and `Final` name these obligations for the project.
The author passes `pairedPower` explicitly to `transfer`. Mathlib supplies
preservation of the discrete limit for the representable reader functor.
Only this particular power is required.

For the constant sheaf, [Routes](../../../../experiments/expressions/transport/Routes.lean)
identifies the comparison with the one in
[ConstantSheafStreams](../../../../Examples/ConstantSheafStreams.lean).
The author proves `finiteWindow n` for every n. Supplying its zero instance
to `transfer` gives a type mismatch between Fin zero and Nat. Independently,
`fails` and `noFinal` refute the two stronger propositions. Each finite set
of coordinate projections gives a locally constant tuple. A common lift of
all projections would make the identity on Cantor space locally constant.
`no_shared_lift` exhibits the missing global section.

## Clients and cost of expression

[Clients](../../../../experiments/expressions/transport/Clients.lean)
uses both authored unfolding proofs. Each reader gets the stream of its own
initial state. In the sheaf case every requested coordinate of a finite
prefix at the chosen Cantor point agrees with the mapped run from zero,
via the constant map from the singleton. Restricting the finite window
preserves every retained bit at **any** point. The missing lift concerns
the family of projections over the whole space. It places no obstacle to
mapping this one run.

The two routes share the mathematical work in Lift and Routes. Direct
Lean uses 19 lines including imports, with projections and the two
directions of the equivalence immediately available. The project uses
23 import or alias lines and nine definitions or proofs. The library
supplies named operations for both directions and handles instances,
cone calculations and dependent proof steps. The host also checks
agreement with the installed counter. This trial shows explicit premises
and reuse, with more setup in the project. It measures neither runtime
nor the cost of obtaining a section. [Delivery](delivery.md) concerns a
different question about executing finite requests.
