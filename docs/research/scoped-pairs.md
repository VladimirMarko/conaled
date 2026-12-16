# Two free edits under binders

Use [`Site.prepare`](../../SquareKit/DependentTheoryMaps/SelectionPlan.lean)
on a term when several requests will use the same binding structure.
Call `state.revise i j v w` to replace free occurrences i and j by v and
w, respectively. Indices start at zero. Reversing both the ranks and the
replacements gives the same term. Equal ranks or either index out of
range give `none`. Continue with the returned state on success. For
a single edit keep [the ordinary selector](scoped-editing.md).

The term supplies symbols, child indices and variables. The caller
supplies the argument labels and root label when observing uses.
Changing labels alone preserves paths and widths. The plan stores widths
and navigation functions. It skips local slots introduced at each
binder. For a parent the next child owns a contiguous block of ranks.
A joint request checks both ranks against that width. It continues
jointly if both ranks lie on the same side of the boundary. Once they
separate it makes two single requests. Neither labels nor variable
names need a decidable equality.

## Conditions for reuse

[`Site.reference`](../../SquareKit/DependentTheoryMaps/PairEdit.lean)
identifies the ordered path list with the paths from `Site.lookup`
for every rank and label assignment. It uses the length of the
prefix before the actual selected leaf. Equality of variable values
alone would fail to distinguish uses after a merge.

Use the checked state at the boundary. The lower-level `put` and
`both` functions require paths to free leaves in this tree. Raw indices
into children can also reach hidden locals. `Ready.apply_eq` proves
agreement with the two reference selections and a fresh selection
after the first edit. `commute` proves that either order gives the
same result on surviving paths. At the fork we update the two distinct
children, preserving every other child by the update equations.
Above it each step changes one child, as in `Site.sibling`.

After a free-to-free change all visible paths stay in their original
order. `Ready.edit` and `Ready.success` justify reusing the entire plan.
The result carries this evidence even after repeated requests. A
different term requires a fresh plan or an independent proof of
`Ready`. Equal counts alone do not establish that proof. A deletion
followed by a duplication can keep the total while changing the paths.
Choosing the intended copy across substitution still belongs to the
[occurrence client](scoped-editing.md).

A cached set of names has a different invariant. Turning the first x
in [x,x] into y leaves both ranks intact but makes the old support
miss y. The second replacement can also remove x completely.
This state retains no such set. Prepare [substitution support](../../SquareKit/DependentTheoryMaps/Support.lean)
again if needed, charging the separate traversal and equality checks.

## What the fork saves

[`Site.fork` and `savings`](../../Applications/Containers/ScopedFork.lean)
project the two sites to container frames with the actual symbols and
child indices. The sibling payload projects to Unit. The generic
[Fork](../../Applications/Containers/Junction.lean) supplies the
longest common prefix and the layer count. The scoped edit proof
keeps the child types, since two children can extend their contexts
by different amounts.

In the section *Going Underground* of
[Why walk when you can take the tube?](https://personal.cis.strath.ac.uk/conor.mcbride/pub/Holes/Holes.lhs)
a run of single open children is recorded with closed siblings.
Here the two requested ranks can share a path even if other children
contain free occurrences. The plan keeps those other widths for the
next request. Even a child invisible from the root can refer to a
local binder. We share a descent for this pair and keep the full
paths available. Compressing runs persistently would need a client
that can use the compressed result.

## Replay and costs

Run the [client](../../Examples/ScopedPairs.lean) in the project shell.

```sh
lake build Examples.ScopedPairs
lake env lean -j1 -EhasSorry Examples/ScopedPairs.lean
```

The client checks both paths against two independent lookups and
against a fresh ordered walk. It compares the observed uses after
the edits, after a reversed request merging names and after each
of eight further updates starting from the original state. For
each row the last three columns describe the shared stem and the
two remaining paths including their divergent steps.

| Selection | Nodes | Uses | Plan cells | Walk steps retained | Blocks separately | Joint blocks | Separate copies | Joint copies | Stem | Left | Right |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 64 local siblings before the fork | 131 | 2 | 391 | 130 | 259 | 130 | 130 | 65 | 64 | 1 | 1 |
| 64 independently closed siblings | 259 | 2 | 775 | 130 | 259 | 130 | 130 | 65 | 64 | 1 | 1 |
| Separate branches at root | 259 | 4 | 775 | 260 | 258 | 257 | 130 | 129 | 0 | 65 | 65 |
| First two of 1024 | 2047 | 1024 | 6139 | 10240 | 21 | 11 | 20 | 10 | 9 | 1 | 1 |
| First and last of 1024 | 2047 | 1024 | 6139 | 10240 | 30 | 29 | 20 | 19 | 0 | 10 | 10 |
| Hidden subtree before the pair | 2051 | 2 | 6151 | 4 | 7 | 4 | 4 | 2 | 1 | 1 | 1 |

The first row hides a local variable at each parent. In the second,
each sibling binds both of its own leaves. Its standalone free walk
is empty by `sealed_empty`. The extra 128 nodes cost 384 plan cells
without changing either path or the block and layer counts.

For N nodes, preparation inspects N constructors, follows N−1 child
edges and adds N−1 widths. A visibility test at a leaf can follow as
many right injections as there are surrounding binders. Count one
plan cell for each variable or empty child list, one extension for
each edge and one join for each nonempty child suffix. This gives
3N−2 cells. These are structural counts. Closure representation,
integer sizes and sharing affect actual memory.

A fresh walk also traverses N nodes and tests visibility. It builds
the listed path steps, appends lists at child boundaries and scans
up to i+1 and j+1 entries for the two ranks. A single ordinary
lookup can avoid building every path, though it can rescan subtrees
when counting uses. On the hidden subtree, a walk stores just four
path steps. Building 6151 plan cells for one request looks expensive.
For eight requests, compare eight walks of 2051 nodes each with one
preparation of 2051 nodes and 32 joint block visits. These counts
cover only selection. The same plan survives every update here,
so there are zero width repairs.

A shared block still compares both ranks, just as two separate visits
would. Both answer paths still require their full lengths in steps.
The copy model charges one application node per rebuilt layer.
At the junction two child changes share one application. The two
paths of length 65 in the first row save 65 layers, while the
first and last selections in the full tree save only one layer when they
diverge at the root.

Each update also has to lift the replacement names through binders.
Updated child functions can retain old children and add equality
tests to later accesses. Observing the whole result with `uses`
visits N nodes again, with the additional cost of these accesses,
binder projections and assembling the ordered list. The client
does this at every repetition and checks against two list updates.
Thus the selection savings do not predict a speedup for a client
that always reads the entire answer. For long histories measure
the retained updates separately before choosing this representation.
