# Strict substitution and selected packet encodings

[WeakSum.lean](../../experiments/local-universes/WeakSum.lean) tests a dependent
sum with a choice of encoder for [#862](https://github.com/VladimirMarko/conaled/issues/862).
The second component is a lane number. The number of legal lanes depends
on the header and row. As a test of a context-dependent choice, the native
encoder reverses each range when the batch size is even. This is a
constructed finite example. Its display families already reindex strictly.
Its chosen pairing and dependent elimination have only comparison laws
when the encoder is selected afresh.

## Which hypotheses apply?

Use sets in one Lean universe as contexts, all indexed families as types
and arbitrary functions between fibers as maps. Comprehension sends a
family to its first projection. The checks correspond to [Lumsdaine and
Warren, §§3.1–3.4, in particular Definition 3.1.3 and Lemma 3.4.4.2](https://arxiv.org/pdf/1411.1736#page=15).

* `pullback` gives the unique map over a prescribed base component by
  choosing each second component. `comprehension` recovers all maps over
  a context uniquely. The same calculation after pulling back the target
  handles a changing context.
* Unit is terminal by uniqueness of functions into a singleton.
  `productCone` supplies binary products. For a projection from the total
  space of A and a family C there, use the product of C over each fiber
  of A. `curry` and `curry_natural` give the required bijection on maps
  from a test family and its naturality. Every map into a set is
  isomorphic over that set to its family of preimages, via the point
  paired with reflexivity and the inverse forgetting the equality.
  Thus testing on families suffices for the slice. Constant families
  include product projections. This checks (LF) in this setting.
* Any permutation of the usual dependent sum gives a valid pairing.
  Eliminate by decoding and transporting along the inverse law. `beta`
  proves the computation. Reindexing a permutation pointwise again gives
  such an operation, even if a new selection would differ.

## What changes for the author?

Choose the two displays A over U and B over V once. A row names an
element i of U and a function from A i to V. The space of these names
and its decoded sum are independent of the batch. Form the pairing and
eliminator once over that space. Reindex by composing the naming function.
`name_change`, `strict_pair` and `strict_split` then compute by reflexivity.
This specializes the local universes construction to a fixed pair of
displays. There is no need to select a permutation on a new batch.

Directly, passing from encoder e to f requires decoding by e and
encoding by f. `paste` cancels the intermediate choice. `pair_compare`
checks the selected value and `split_compare` transports the dependent
method and its result. For batches of four, three and two rows the two
successive injections both omit row zero. On the retained five-lane
payload the selected lane runs through 4, 0 and 4. Checking just the
composite would hide the mismatch. The split representation chooses
identity throughout. Even the identical carrier and arity cannot
recover lane 4 from lane 0 without the encoder.

The direct route needs an inverse law and a dependent cast even after
the layout has been specified. The named route moves these steps to
the comparison with native data. It still needs both display names and
a stable generic layout. One single-worker Lean profile of the whole
experiment reported 45.1 ms elaboration and 13.6 ms type checking.
That includes both routes, the structural lemmas and controls. It gives
no timing advantage to either route.

For a narrower comparison I kept the common family calculations, names,
eliminator and computation proof in both files. One variant adds
`split_compare`, `compareAt`, `pair_compare` and `paste`. The other
adds `pull`, `introAt`, `splitAt` and the two strict laws. Both omit
the batch tests. Medians of three alternating single-worker runs with
the Lean profiler threshold set to zero were as follows.

| Extra obligations | Elaboration (ms) | Type checking (ms) |
|---|---:|---:|
| Transport between choices | 25.4 | 8.76 |
| Fixed generic operations | 28.4 | 8.48 |

These are different obligations. A caller recovering a specific encoding
from fixed generic operations would still pay for the comparisons.

Retain this construction as a test. Use fixed names for clients free
to choose the representation. Keep the explicit comparison at an
existing encoding boundary. For [#853](https://github.com/VladimirMarko/conaled/issues/853),
a move from native to named pairing requires an invertible comparison
and the transported method for dependent elimination. Reject a move
with just an equality of carriers. The mixed cubical application still
needs a display representing the parameters and a comparison preserving
the specific whole filler and local patch through substitution.
The set-level product argument supplies neither of these mixed laws.
