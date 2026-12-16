# Retaining a proof selection

For a short argument such as `cb t`, write it explicitly. For repeated
review in a structured editor, record the edits as they happen. A reviewer
can then approve a whole group once and choose which branch to follow at
each actual duplication. If the history is missing, obtain a new approval.
Reconstructing a possible sequence from the endpoints leaves the central
question unanswered.

## One final text, two original calls

In [the earlier proof](../choices/README.md), T chains two crossings
P and Q. One edit wraps T in a fresh P followed by its inverse.
Another replaces Q with the inverse of P followed by a fresh T.
Both produce exactly the same final text. The original P occurs
at the back in the first history and at the front in the second.

The [alternative](contrast.md) and [caller](caller.md) probes
also exposed a trap in using the previous `copied` request as an oracle.
That request was written for a fresh choice. It asks for the **outer**
chain head. A cancelling prefix happens to put another chain there.
Wrap the whole proof in two symmetries instead. The outer head becomes
symmetry. The original chain is two arguments deeper, just as in the
first history.

The [executable commands](../../../../experiments/expressions/history/Across.lean)
move the group together. In the replay, the path below the thirteen
lambdas to the original group is two argument steps for the wrap and
empty for the change to Q. The double symmetry gives two argument
steps as well. Both histories of the unmodified cancelling prefix pass.
Now change the witness of just the last P from cb to other. Replaying
the wrapper fails to produce those entries. Inserting the changed
material at Q succeeds. Replacing P by a fresh identical P loses the
selection even when an identity edit would preserve it.

## What carries the identity

Start with the exact parsed entries, enclosing declaration and an
approved decomposition into [one place](../../../../experiments/expressions/history/Place.lean).
Leading declarations stay fixed. Pair each parameter in the type
with the corresponding lambda. Here the pointwise proof has twelve
parameters. Its last lambda t does not match the result binder s.
Keep it as a separate local. The place records the surrounding
applications as one-hole frames. `Place.address` identifies the
corresponding absolute path in the draft.

Each [edit](../../../../experiments/expressions/history/Edit.lean)
plugs the actual group into its new position. A true copy inserts it
in both branches and chooses one for all protected paths. Changing a
subtree inside the group requires divergence from every requested
path. The `untouched` and `retained` proofs carry surviving draft
positions and their subterms across any successful script. A failed
step terminates the script. An inserted application can have the same
value as an existing one. It receives no selection through equality.

A parameter edit carries every named domain pair into a telescope with
distinct final names. Removal and relabelling of old binders are outside
the policy. The [owner theorem](../../../../experiments/expressions/history/Rename.lean)
maps every old slot to the same label at a valid destination.
The old slot of cb moves from 4 to 5 after insertion and to 1 after
exchanging cb with other. Inserting just after X keeps cb at 4 while
changing references to X in subsequent domains. Moving a before X
passes the idea of retaining named pairs but fails source translation
with `unknown name X`. Rebuild each accepted revision. Commands batched
in a single script need a valid output. No validity of intermediate
telescope orders is promised.

[Each mark](../../../../experiments/expressions/history/Mark.lean)
is a first-order expression of named references, constants with their
ordered levels, and applications. Render it at the current indices.
Check every referenced owner against the actual expansion as well as
its exact value in the installed projection. The [replay theorem](../../../../experiments/expressions/history/Replay.lean)
uses the prior installation theorem for both revisions. `transported`
relates the installed results directly using the existing syntax
renaming. [Level controls](../../../../experiments/expressions/history/Ordered.lean)
reject a reversal of universe arguments. The ordinary front end still
has its fixed level table.

Only application steps are allowed within the group. If a protected
path arrives at a written guess, the **entire fill** must match.
An old approval for the call a t inside an omitted endpoint therefore
survives only with the same slot and renamed application. This worked
on the proposal and ordinary installations after binder insertion.
The [scope assessment](scope.md) explains why an inner call alone
would be insufficient. There is no persistent identity for an
elaborator event. As in the omission experiment, the author tools
own the reserved use of guess. The proof relates parsed entries
and supplied snapshots, conditional on the actual build and loading
route for those inputs.

## Independent transfer

After [freezing the library](../../../../experiments/expressions/history/frozen.sha256)
I asked a separate session for a proof task. The [prompt](prompt.md)
came from the same session as the incremental research. I implemented
it. This tests a new task, with no independent author-time measurement.

The [predicate proof](../../../../experiments/expressions/history/predicate.forms)
transports u along e twice. Protect the inferred P y, the head of the
left transport and its references e and u. [The client](../../../../experiments/expressions/history/Predicate.lean)
also protects the outer pair. Changing the right witness to v passes,
as does that change followed by swapping the parameters u and v.
Replacing the left transport by a new proof t of P y loses the
selection. A proof of the right proposition is insufficient.

Two requests exposed actual limits.

* Duplicating the result into a pair of pairs elaborated successfully.
  Replay rejected it because the approved result type stayed fixed.
  Adding a parameter to consume the larger pair produced an example
  with the original result type. Both choices then passed, at paths
  ending in argument/function/argument and argument/argument.
* After exact duplication, changing the witness in the right
  copy's **left** transport disagreed with the recorded duplication
  regardless of which copy had been selected. Here the intended
  witness change is u to v. The frozen client could retain the left
  pair and introduce a fresh, different right sibling by wrapping
  instead. That history has a different meaning.

[Separate additions](../../../../experiments/expressions/history/Boundary.lean)
allow restating the goal and editing an unselected sibling while
retaining every frame direction. The new proof and statement still
undergo the full checks. The [second trial](../../../../experiments/expressions/history/After.lean)
accepted the actual larger pair. On the fixed-result example, changing
the sibling passed when following the left copy. When following the
right copy even a proposed rewrite of the entire left sibling failed
to explain a change inside the right copy. This is evidence for
explicit support for those edits. It gives no mathematical implication
between an old and a revised statement.

## Recurring work

Compare three independent changes to the original pointwise proof.
Counts below concern a reviewer already protecting the first crossing.
All three new proofs need checking on every route.

| Route | Disjoint rewrite | Insert after cb | Exchange cb and other |
| --- | --- | --- | --- |
| Exact draft approval | Renew | Renew | Renew |
| Wildcard predicate fixing the header and front witness | Pass | Revise header | Revise header |
| Entire fixed reference | Revise | Revise | Revise |
| Explicit ordinary argument | Keep cb t | Keep cb t | Keep cb t |
| Recorded script | One change | One insertion | One exchange |

The [existing comparison](../choices/README.md) uses a different
disjoint rewrite, also within Q. Its 645-byte wildcard predicate and
674-byte reference both reject either parameter edit. The wildcard
accepts the decoy, which keeps the expected front witness. Even an
independently supplied full reference for the new proof cannot tell
which of the two histories produced identical text. Explicit arguments
are cheap and matter for the mathematical choice. A duplicated
argument can be equally explicit in either copy.

Replay needs one initial selection for these three changes and zero
renewals. A copy needs one branch decision. An erased selection needs
a new approval to continue. The negative controls exercise those
refusals without silently obtaining approval. The script author here
wrote each branch by hand, including the operands of a replacement
and the intended context order. There is no editor recording these
operations automatically yet. A user reconstructing them by hand
would usually do less work by choosing again.

Keep the approved draft or an immutable reference, its full expansion,
the installation, the group and enough commands for replay. The
ordinary draft is 674 bytes, the cancelling prefix produces 839 and
the decoy 842. The predicate draft takes 222 bytes. Its expansion
also takes 222 because P y with parentheses takes the same five
bytes as guess. The larger statement takes 352 and the variant with
a consumer takes 424. These are file lengths. They exclude loaded
environments, provenance and command storage. Count code separately
with `wc -c *.lean` in the experiment. The runner imports both
installations and checks agreement again for every mark, even when
several belong to one call. It also checks the initial approval for
diagnostics. This implementation trades repeated work for direct
reuse of independent checks. No compilation or latency saving follows.

## Replay

Run the [previous suite](../choices/README.md#replay) from the repository
root. Pass its absolute evidence directory as `base`.

```sh
bash experiments/expressions/history/replay.sh "$base"
```

The [runner](../../../../experiments/expressions/history/CheckHistory.lean)
reads each supplied installation independently. Each acceptance line
prints the old and new group paths and the new scope, nearest first.
Read b as a lambda body, f as a function and a as an argument.
[Controls](../../../../experiments/expressions/history/controls.sh)
require the exit status and diagnostic for each case. The initial
pointwise fill uses both installations. The predicate history runs on
the ordinary installations after the omission tool has checked both.
New forms come from [pointwise edits](../../../../experiments/expressions/history/cases.py)
and [predicate edits](../../../../experiments/expressions/history/transfer.py).
The [dependent order control](../../../../experiments/expressions/history/domain.py)
runs separately because it must fail before a project exists.

See the [brief](brief.md), [alternative](contrast.md), [scope](scope.md),
[caller study](caller.md) and [decision](synthesis.md) for the assessed
options and their limits.

[Checked specializations](../../../../experiments/expressions/history/Evidence.lean)
select the entire inferred application and the left transport witness.
The replay restores the original names of two private level controls
in a temporary directory for comparison with the pre-transfer hashes.
