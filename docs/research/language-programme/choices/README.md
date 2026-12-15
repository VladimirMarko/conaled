# Which choices should survive an edit?

**Write short arguments explicitly. Verify the complete expansion
against both installations. Use a local check when a reviewer cares
about particular calls and wants to allow other changes.** Keep
the check in the library. For now, request a fresh selection on a
changed draft. A user who needs agreement with an independent
derivation should keep the complete reference.

## A copy can pass the wrong test

In the [pointwise proof](../omit/README.md) the caller supplies
two proofs of the same equation. The first crossing should use
the parameter named cb applied to the enclosing t. Replacing it
with other t preserves the theorem type. That witness was already
explicit in the author's source. Running inference again faithfully
implements either choice.

Take the first crossing P, second crossing Q and the entire proof
T joining P to Q. Keep P in place, follow it by its inverse, then
use T again. Now change **only the final copy of P** to use other.
An exact test on the first crossing still succeeds. If the author
wrapped the old proof with a cancelling prefix, the occurrence to
protect is in the final copy. If the author expanded only Q, the
occurrence to protect is still at the front. The two histories can
give identical text. Even the full new proof cannot tell us which
edit took place.

[Three assessments](brief.md) preceded the decision. The
[contract investigation](contract.md) produced the cancelling
prefix and a binder insertion that defeats checking bare indices.
The [author assessment](author.md) costed explicit endpoints and
a proposed display. The [alternative](alternative.md) ran a
second draft as a predicate with the existing checker. All three
worked in separate fresh contexts on the same pinned sources
with the same requested model and effort, gpt-6.3-astra high.
The agreement provides no evidence of model diversity. I preserved
their reports and checked the main cases separately.

The alternative is attractive for a stable interface. In the second
draft, leave unconstrained arguments as guess, even where inference
could never fill them. Only run the comparison against the recovered
proof. The resulting draft fixes every other declaration and the full
header. For the cancelling prefix it accepts a change elsewhere,
just like the local check. Unlike the local check it would also
protect the implementation of cross elsewhere in the file.

## What the trial checks

A [requirement](../../../../experiments/expressions/choices/Requests.lean)
gives the steps to take from the body of a named theorem. For the
original witness, descend through twelve parameters and t. Check
the head of the six-argument chain, the head of its fifth argument
cross and the exact sixth argument of cross. The expected expression
is the application of bound variable 4 to bound variable 0, with
source labels cb and t. Each index counts from the innermost
binder, starting at zero. The [driver](../../../../experiments/expressions/choices/Examine.lean)
selects the declaration and requirements by name. A failed check
reports the mismatching requirement numbers in list order.

The [selection theorem](../../../../experiments/expressions/choices/Path.lean)
starts with an approved draft read from bytes, an explicit expansion,
a supplied base and an installed environment. It combines
[expansion and correspondence](../../../../experiments/expressions/reuse/Choice.lean)
with a separate, nonempty list of requirements. The paths use the
function, argument and lambda body directions of the
[extraction experiment](../../../../experiments/expressions/auxiliary/Expand.lean).
Repeated body steps extend the source context. Only a successful
projection can pass. For each requirement the theorem gives both
the selected source labels at their specified indices and the
expected projected expression in the installed value. It applies
separately to the proposed and ordinary installations with the same
draft, expansion and requirements.
The checked specialization `first_argument` derives the labels cb and t
and the installed application at the first crossing from this theorem.

[Ordered levels](../../../../experiments/expressions/choices/LevelPath.lean)
remain part of constant identity. The ordinary resolver uses a fixed
level table. In the separate [explicit universe route](../universe/README.md),
path projection commutes with symbol replacement. A checked field
therefore has the projected level choices of its specification.
The controls separate the two lift levels and distinguish the outer
and inner argument orders of a nested call. These are Lean expression
controls. The proof command does not support arbitrary polymorphic
applications.

The approval identifies the entire parsed guess draft. Regrouping
a left-associated application or changing whitespace may preserve
that draft. A changed parameter list, extra copy or even a harmless
proof edit requires a fresh choice. This policy offers no automatic
transport. During the replay, a new approval means deliberately
supplying that case's draft with the indicated independent demands.
The host supplies both inputs. There is no authentication service.
Review the initial choice, especially if derived from an installed
build. Reproducing a mistake faithfully still passes.

The theorem concerns parsed entries, written proof bodies and
supplied snapshots. It omits generated computation proofs, paths
into domains and arbitrary extraction of helper theorems. A path
ending at a constant protects its name and levels. A path ending
at a proof compares its projected syntax, even if another proof
would be accepted by conversion. Follow additional paths or use
a whole reference when the implementation of a dependency matters.
The [source resolver](../../../../experiments/expressions/correspondence/Source.lean)
pins imported theorem interfaces and compares imported definitions.
The host still chooses the files, checks shorthand against its
draft in Python, captures the environments and ties the two runs
together. The trial assumes the stated search paths and builds.

## Replay

In the project shell from the root, run

```sh
bash experiments/expressions/choices/replay.sh
```

The [replay](../../../../experiments/expressions/choices/replay.sh)
prints its evidence directory. It runs the existing assistance and
ordinary build for the pointwise transfer and two versions of the tree
proof. The [edits](../../../../experiments/expressions/choices/edits.py)
are ordinary proofs. The [controls](../../../../experiments/expressions/choices/controls.sh)
exercise both stale and renewed approvals.

| Change | Observation after selecting on the current draft |
|---|---|
| Replace cb by other | First witness fails. Restore one identifier. |
| Exchange the equally typed parameters | Original index fails. Selecting cb at 1 succeeds. |
| Add a twin after cb | The binder count changes from 13 to 14 and index 4 becomes 5. The revised check still rejects the twin. |
| Add two copies including one under symmetry | Both the first and the last are selectable. On the altered final copy only the first selection passes of those two. |
| Expand the selected cross into chain and symmetry | Keeping cb is insufficient. The selected operation is gone. |
| Apply symmetry twice to the other leg | First selection and wildcard draft both pass. Exact entries differ. |

The tree example exercises a real inference choice. Lean can infer
a composition via afterMap, or the author can write nested calls.
The two branches compile and pass their respective installation
checks. The requirement on the two nested endpoints rejects
arguments 2 and 4 of the inferred chain on **both** builds.
Changing those arguments explicitly suffices.

## Cost and decision

The pointwise file has 674 normalized ASCII bytes as ordinary code.
A second independently supplied exact copy costs another 674.
A second draft costs 645. On the tree example, the full and partially
specified references take 8,248 and 8,231 bytes. Writing the desired
endpoints in the source itself costs 35 bytes over inference.

The 72-byte request in the author assessment is a proposed display.
The implemented Lean requests cost more. Count lines 1–17 of
Requests.lean for the initial helpers and first selection (584 bytes),
18–20 for the three alternate positions (129) and 22–33 plus 50
for the tree selection and namespace close (598). The separate checked
specialization in lines 34–49 adds 1,032 bytes. The declaration
names and dispatch are in the separate driver. These are file slices,
not the cost of independently executable programs. Reusing the
witness constructor saves work on subsequent selections. The approval
also needs access to the previous draft, 686 bytes for the pointwise
case and 8,196 or 8,231 for the tree. A retained revision can supply
those bytes. An existing ordinary reference can also be reused.
All modes here retain the full expansion for installation checks.

One local [comparison](../../../../experiments/expressions/choices/Compare.lean)
ran 1,000 checks per column on already parsed entries, in milliseconds
per batch, rounded to the nearest millisecond.

| Accepted case | Local demands | Second draft | Exact entries |
|---|---:|---:|---:|
| Pointwise | 13 | 26 | 28 |
| Tree | 41 | 306 | 278 |

These predicates check different things. The local column excludes
the whole approval comparison, as well as parsing, loading Lean,
compilation, correspondence and diagnosis. A single installation
check took seconds. Repeating the process to add local comparisons
costs much more than the observed differences. Run a predicate inside
an existing check if adopting it. This trial establishes no end-to-end
saving or reduction in human review time.

Next, test a recorded edit that carries the selected binders and
calls together. Compare the number of renewed approvals against
the exact draft policy, including an unrelated edit and a genuinely
ambiguous copy. [Scoped substitution](../../scoped-editing.md)
already enumerates descendants of selected free uses. Applying that
idea to a proof requires a correspondence for the actual application
and its bound arguments. Only then test whether a smaller author
interface recovers its setup cost on recurring work.
