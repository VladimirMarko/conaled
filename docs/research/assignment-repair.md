# Repair a dependent call after an index changes

An index n determines the type of a packet's payload p. The
[open proof](../../Examples/AssignmentRepair.lean) projects the
second component of the pair (n,p). Its type mentions the first
projection of the same pair. Change the assignment to n and both the
term and the type change.

## Two kinds of checking

The declaration lives under n and p. The first call substitutes an
index expression and lifts it through the payload declaration.
The second call weakens both arguments again under a fresh natural
number. The payload moves from slot 0 to slot 1. Reading slot 0
would capture the new variable. `residual` computes the substituted
form. The two resulting derivations `earlier` and `later` graft the
same proof using [typed application](../../SquareKit/DependentMetavariableCertificates.lean).
The two declarations indexed by a Boolean have interchangeable
judgments and the same implementation. Their call tags remain
observable before grafting. There is no claim of distinct proof bodies.

For an actual change of expression, replace double n by n at input
2. The object argument changes, the old payload proof needs a new
context, and rank 5 no longer fits. For a change of valuation alone,
the same open derivation remains valid. The [packet replay](../../Examples/IndependentPacket.lean)
checks an ordinary value against the bound n+2. It cannot tell
whether an in-range rank still denotes the requested item.

The [file trial](../../Examples/AssignmentTrial.lean) checks that
second obligation in Lean against a table of names. `proposal`
enumerates candidate ranks. `accepts` checks multiplicity and lookup
independently, then checks the slot, index and proof tag. `checked`
gives successful machine replay for an accepted concrete selection.
An accepted question mark records a pending decision. The open
derivation still exists but the call lacks a selected value.

## Matched held-out edits

Following [the authoring strategy](https://github.com/VladimirMarko/conaled/issues/900#issuecomment-7770808039),
we fixed the task and comparison before an independent setter chose
the rosters and changes. Two fresh agent contexts received the same
instructions, old assignments, tables and abbreviated goals. Both
could read their task file and the repository authority guide. One
also received the assignment differences below. Each returned CSV
without access to the implementation, other submission or key.
Up to two corrections were available on the same checks.

| Observation | Goals | Goals and differences |
| --- | ---: | ---: |
| Task file in UTF-8 bytes | 1547 | 2039 |
| Answer bytes including final newline | 120 | 120 |
| First submissions matching the independent key | 12 of 12 rows | 12 of 12 rows |
| Corrections | 0 | 0 |

The common material cost 1009 bytes of instruction and 538 bytes of
data. Preparation involved one setter, two authors, the two Lean
files and an independent answer key. Both submissions matched that
key byte for byte after adding a trailing newline. `submitted` records
their common result. The Lean replay checks every row and rejects
five single-field errors. The author files were prepared separately
from the Lean implementation. The replay reconstructs the assignment
differences and renders expanded goals with `display`.

Each author supplied 12 new indices, six slot changes, nine concrete
rank changes and three unresolved choices. No proof tag changed.
A and C reuse the same item with different tags. E and H reverse
those calls. E's old rank fails the bound. A's old rank selects oak
instead of elm. I needs a choice between two bees. F and L have
lost their items. No author wrote a proof or edited an old declaration.
Both arms use one shared object proof, two environment constructions
and per-call host checks. No incremental savings in proof checking
were measured. The host replay used Lean 4.35.0. Model names,
versions, configurations and resource budgets beyond the stated
correction limit are unavailable for this trial. We did not measure
token counts or isolated inference times. This is one small file task per
arm. The extra display cost 492 bytes and did not avert any observed
retry. Keep it available on request. A claim about productivity
would require harder independent trials.

## Replay material

The shared task file follows. Append the second block to reproduce
the assisted file. Inspect `calls` and `submitted` or evaluate
`SquareKit.AssignmentRepair.display true` after importing
`Examples.AssignmentTrial`.

```text
Repair all uses of one open packet proof. The template is n : N, p : B(n) ⊢ snd(pair(n,p)) : B(fst(pair(n,p))). Contexts are listed oldest first. Scope S has n,p. Scope D has n,p,fresh with fresh : N added last. In the notation for assignments below retain n as the index variable instantiated at its new value, write p as a numeric de Bruijn slot counted from the newest (0), and designate an item of B(n) by a separate zero-based rank. There are n+2 choices in a roster. Indices n change and rosters change. Goal lines abbreviate the template instantiated with the new n and indicated scope. Restore the old named item and original proof tag for each call. Both proof tags 0 and 1 inhabit the same judgment. If a name is missing or ambiguous, output ? for rank instead of guessing. Keep repeated calls separate. Retain call order. Respond only with one CSV row per call, no header, using
id,n,pSlot,rank,tag
Example for a deep call labeled X with n=2, payload at slot 1, chosen rank 0 and tag 1
X,2,1,0,1
Roster ash elm oak fir -> fir oak yew ash elm
A was S rank 1 tag 0. Goal D n=3
B was D rank 3 tag 1. Goal S n=3
C was D rank 1 tag 1. Goal D n=3
D was S rank 2 tag 0. Goal S n=3
Roster fir oak yew ash elm -> ash elm oak fir
E was D rank 4 tag 0. Goal S n=2
F was S rank 2 tag 1. Goal D n=2
G was S rank 0 tag 1. Goal S n=2
H was D rank 4 tag 1. Goal D n=2
Roster fox bee owl ant yak ram -> ram bee fox bee
I was S rank 1 tag 1. Goal D n=2
J was D rank 5 tag 0. Goal S n=2
K was D rank 0 tag 1. Goal D n=2
L was S rank 4 tag 0. Goal S n=2
```

```text
A n 2->3, p 0->1, elm at 1 -> [4], tag 0
B n 2->3, p 1->0, fir at 3 -> [0], tag 1
C n 2->3, p 1->1, elm at 1 -> [4], tag 1
D n 2->3, p 0->0, oak at 2 -> [1], tag 0
E n 3->2, p 1->0, elm at 4 -> [1], tag 0
F n 3->2, p 0->1, yew at 2 -> [], tag 1
G n 3->2, p 0->0, fir at 0 -> [3], tag 1
H n 3->2, p 1->1, elm at 4 -> [1], tag 1
I n 4->2, p 0->1, bee at 1 -> [1,3], tag 1
J n 4->2, p 1->0, ram at 5 -> [0], tag 0
K n 4->2, p 1->1, fox at 0 -> [2], tag 1
L n 4->2, p 0->0, yak at 4 -> [], tag 0
```
