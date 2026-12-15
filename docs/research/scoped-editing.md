# From an index to a scoped edit

Give the caller a term, its child labels and a zero-based index
in the ordered list of free uses. Names and labels may repeat.
Slots bound by an enclosing binder are absent from that list.

## Why prove the prefix?

Suppose every use has type `Unit` and carries label 7. Editing
the wrong use to the only inhabitant of `Unit` leaves every test
of the resulting term unchanged. Instead read the returned path.
At each child, collect the preceding siblings and continue in that
child. An exact selector must encounter precisely the requested
prefix. This property also determines the rank in an all-equal list.

The search splits child blocks by length and recurses in one child.
Its proofs carry the preceding prefix, the selected variable and
the effect of **every** replacement. Each binder extends the variable
type on the left. The selected variable and every replacement enter
on the right. Replacing the old variable restores the term. Editing
commutes with renaming even when two variable names merge.

The external index checks its bound, then selects a labelled
`Slot`. The slot supplies the list split. This route needs no
equality on variables or labels. It computes the list and
can collect the same subtree again at several depths. Use it as
a reference implementation.

## A choice after substitution

Replace each use of a pair by another pair. The two choices for
the second original use are now indices 2 and 3. Both refer to the
same variable with label 7. Editing one leaves the other alone.
An image consisting of a local use alone leaves no choice at all.
The destination list takes each free use of the image in order and
inverts the substitution equivalence with the same original slot.
Mapping back recovers the same original rank paired with the entire range of image ranks.

For #1099 retain the specific source slot and the edit witness.
A sole destination warrants automatic transport of that occurrence
under this substitution. With several destinations require a new
choice or an explicit policy. With none, retire it. A change to an
unrelated concrete file still needs its own correspondence.
None of these tests retype an edited dependent proof or recover the
author's intention from equal printed declarations.

## What a support buys

A finite expression supplies its own finite list of uses even over
an infinite variable type. Projecting away labels and removing
duplicates needs decidable equality on variables. Every member
is necessary. Two Boolean renamings, one constantly false and one
testing for that member, produce different terms. Conversely,
substitutions agreeing at every free use produce identical terms.
For an endosubstitution fixing every passive variable, a cached
support disjoint from active variables allows us to return the
original subtree.

[McBride, *Everybody’s Got To Be Somewhere*](https://arxiv.org/pdf/1807.04085)
packages support as a thinning into an ambient context and can
use that thinning when no active variable remains. The pilot
caches lists beside ordinary expressions. It needs no ambient
enumeration. If passive variables move to a different context,
the raw representation may still require a full renaming.
The skip theorem concerns ordinary substitution where the passive
part is identity. Preserve ordered occurrences separately for edits.

Count original expression constructors examined for substitution
with every branch demanded once. A binary root has two perfect
children of depth three, all leaves free. One child uses only true
and one only false. Requests may replace true and must fix false.
Preparing both children visits 30 nodes and leaves two singleton
supports. Each warm traversal processes the root and the 15 nodes
on the active side. The ordinary traversal processes all 31.

| Requests against one tree | Ordinary visits | Visits including preparation |
|---:|---:|---:|
| 1 | 31 | 46 |
| 8 | 248 | 158 |

Each request also tests two support entries. Preparation produces
16 use records before deduplication. The counts exclude list work,
binder lifting, observing the returned tree and allocation. Child
functions can repeat work on repeated demand. No timing or general
speedup follows from these counts.

## Replay

Build and run the [examples](../../Examples/ScopedSites.lean)
in the project development shell.

```sh
lake build Examples.ScopedSites
lake env lean -j1 -EhasSorry Examples/ScopedSites.lean
```

For an external address use [`lookup`](../../SquareKit/DependentTheoryMaps/Site.lean).
`lookup_none` specifies the out-of-bounds case. `lookup_exact` gives
the exact prefix length and the effect of every replacement.
Starting at an indexed observation instead, use `chooseSlot` with
[`split`](../../SquareKit/DependentTheoryMaps/Occurrences.lean).
The original existential `locate` and `edit_origin` follow from
the selector. `descendants_ranks` recovers both original and
image indices. The two lists printed by `edits` place the sole true
at the third and the fourth position respectively.

The [support module](../../SquareKit/DependentTheoryMaps/Support.lean)
allows any prepared list with the same membership. Its default
constructor removes duplicates. At child depth ten, eight requests
print `(4094, 2, 32760, 20478)` for preparation visits, total stored
support entries, ordinary visits and visits including preparation.
