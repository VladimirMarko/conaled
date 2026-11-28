# Optional map deletion and Modify

Issue #587 recovers the map material from local donor
`20a5b5537a704be016d09e4eb31db0dad8a12d61` through `Search.OrderedMap`.
`DeleteOps` extends the existing binding-only `Ops`; implementations that only
bind retain their existing interface.

## Source correspondence

The donor's `docs/research/fdsa-adt-refinement.md` pins the July 27, 2026
[FDSA manuscript](https://fdsa-book.net/functional_data_structures_algorithms.pdf),
SHA-256 `9633e91729287dff6cff7c390546d8354b3f3d292fed3eb4cad2b66c891d1645`.
Chapter 6 is by Tobias Nipkow. Figure 6.2 on printed pp.80–81 gives the Map
contract; Exercise 6.2 on printed p.83 replaces update/delete with Modify.
These identities are retained donor provenance, not a claim of a new download.

The companion Isabelle revision is
[`f86f290225eebcc52c1ae7dba2e098f405f51c21`](https://github.com/isabelle-prover/mirror-isabelle/tree/f86f290225eebcc52c1ae7dba2e098f405f51c21).
Its `src/HOL/Data_Structures/Map_Specs.thy` has donor-recorded SHA-256
`54e97e50dc6e44d4d5533b92a109b50e781520c99bd0c50637b42470493b3e5d`.
The complete Isabelle copyright, BSD conditions and disclaimer are retained
beside the adapted contract in
[`DeletionInvariant.lean`](../../Applications/Search/OrderedMap/DeletionInvariant.lean).
The donor's historical INT/XA01 labels identify provenance, not live issues.

All declaration names below are in `Search.OrderedMap` unless qualified.

| Source or donor obligation | Current declarations |
| --- | --- |
| Figure 6.2: empty meaning/validity and bind/delete meaning/closure | `ValidDeleteLaws` in `DeletionInvariant.lean` |
| Valid-input semantics through the existing independent observer | `DeleteOps.restrict`, `ValidDeleteLaws.restrict`, `DeleteLaws.restrict_iff`, `DeleteLaws.valid` |
| Donor `Map.lean`: update/update/delete from arbitrary valid starts | `deleteClient`, `ValidDeleteLaws.client_intermediate_valid`, `client_lookup`, query corollaries and `client_observation_agrees` |
| Donor `AList.lean` and function realization | `deleteAlists`, `deleteFunctions`, their `DeleteLaws` and derived `ValidDeleteLaws` |
| Exercise 6.2: optional-value callbacks and both law transports | `ModifyOps`, `ModifyLaws`, `ModifyOps.toDeleteOps`, `DeleteOps.toModifyOps`, `ModifyLaws.toDeleteOps_laws`, `ValidDeleteLaws.toModifyOps_laws` |
| Unconditional Map→Modify→Map | `DeleteOps.toDeleteOps_toModifyOps` |
| Valid-input reverse observation and closure | `ModifyLaws.round_trip_lookup`, `round_trip_valid` |
| Donor `SetMapContracts.lean` map clients and boundaries | `Counted.ops`, `Counted.laws`, `Examples.MapDeletion` |
| Donor `MapModify.lean` sequence, invalid raw state, AList and history controls | `Examples.MapModify` |

These modules and examples are public imports of `SquareApplications`.

## Contracts and checked uses

The raw certificate groups selected and unaffected keys into one semantic field
per mutation, exactly as the donor's six-law presentation. It requires no key
decision, payload equality, inhabited payload, finite support, or injective or
surjective observer. Key decisions are local to `write`/`erase`, concrete
adapters and the existing `DeleteLaws` bridge. Key, payload and carrier universes
are independent.

Closure witnesses construct the actual valid-subtype operations.
`DeleteLaws.restrict_iff` identifies their existing observer-facing laws with
the six raw laws plus lookup agreement on valid states. `restricted_square`
feeds the forward bridge to the existing `bindAllSquare`; it runs the original
raw operations under the subtype. No new generic refinement hierarchy is added.

`deleteAlists` extends existing `alists` with actual `AList.erase`. Its proof
reuses `alists_laws` and adds deletion once, then derives the raw certificate.
`deleteFunctions` extends `functions` with actual `Function.update m key none`.
`Counted` adds an even metadata counter and increments it by two per mutation.
The arbitrary-start client retains each intermediate validity certificate.

`Examples.MapDeletion` checks a seeded third AList key, actual entry order,
coinciding keys, AList/function observation agreement, an infinite-support start,
and genuine absent deletion after the client. That last operation leaves the
observation unchanged but increments the counter from six to eight.
`alist_lookup_not_surjective` proves the finite AList boundary rather than
assuming every partial function has a finite representative.

`Examples.MapModify` starts with a different key already present. Creation,
identity, overwrite and deletion give selected values `some false`, `some false`,
`some true`, `none`, with counters 2, 4, 6, 8. Identity observation uses the public
Modify law; a counter projection proves unequal states. Both bind and delete
on the invalid counter-one state consume unconditional raw record recovery.
The separate history implementation uses validity `True`: it adds one if
`f none = none` and two otherwise. Identity at a present false value and its
reconstruction have equal whole lookup functions by the public reverse theorem,
but counters one and two.

Empty keys permit initialization. Empty payloads still permit deletion and
modification with hidden-state change. An empty carrier cannot provide either
operations record's `empty`. Stored false and stored optional none are distinct
from absence; treating only `some true` as present loses information.

## Recovery boundaries

The two round trips have different strengths: the forward theorem equates the
whole raw operations record without assumptions; the reverse theorem equates
lookup functions and preserves validity only on valid inputs. Neither supplies
callback counts or execution costs.

Actual Mathlib AList is not the book's ascending ordered-list algorithm.
This recovery does not claim full BST/interval-list algorithms, the donor's
separate `SquareKit.ValidGraphs` framework or `Examples.ADTRefinement` composition
suite. The absence/false control does not prove C06-035 embedding and normalization.
The #588 set recovery remains recorded separately. The per-path
[donor ledger](../history/textbooks/checkpoint-012/books/common/analysis/donor-dispositions.json)
records these boundaries.
