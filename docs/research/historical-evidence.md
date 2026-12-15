# The least evidence for historical compiler retries

Sixteen uses of a shadowed Boolean name once needed sixteen saved
resolutions in the [remote retry checker](remote-retry.md). For this
change, one flag suffices. A second experiment finds four possible
answers with identical diagnostics and only two distinct compiled
reports. A sender can distinguish all four with retry packets.

## What the owner has to remember

Fix the complete capture, including the session and request identifiers,
and the current producer. The caller can submit any typed packet, request
publication at any cut, and read a historical report at any key after
any finite sequence of offers. A possible historical answer has one
resolution per operation in source order.

**Two answers can share a code exactly when their resolution lists are
equal.** In [the evidence proof](../../Examples/StyleEvidence.lean),
`packet_eq` pairs the original tags with one of the lists, preserving
the scope, theme and exact ordered keys. By `replay_iff` that packet
must replay at the original commitment and cannot replay at a different
one. This works at any visible matching entry. Equal lists give the
same initial book for a single commitment and therefore identical
behavior under every continuation.

`outcomes_iff` proves that equivalence for one fixed request.
`sufficient_iff` uses the [information order](../../Applications/Incremental/Future.lean)
to characterize any encoding of any family of possible producers on
that input. Equal codes must imply equal lists. `decoder_iff` gives
existence of a decoder on the image. An executable decoder still needs
enough knowledge of what each code means.

This is a per-capture lower bound. The key and input are already paid
for. Extra evidence includes any external state that can distinguish
two otherwise identical cases. The result counts distinguishable states,
without charging for machine layout. It does not add independent costs
across an archive with correlated producers or hidden duplicate keys.

## A Boolean change

The original rule takes the first matching binding of x. The current
rule takes the last. Missing names agree under both. When the lists
differ, there is a named use and the two resolved literals have opposite
Boolean values. Every named use in this capture reads the same scope.

[The decoder](../../Examples/StyleResidual.lean) does one shared current
resolution and, if the flag is set, inverts only named literals. Changing
every literal would also change unrelated operations such as blue.
`recover_eq` recovers either historical meaning. `no_bit_iff` says a
constant code works exactly for a compatible capture. `minimal` proves
that every sufficient code determines the flag and conversely. Thus a
compatible capture requires one state and a conflicting one requires
two. The uniform implementation stores a Boolean even when its only
reachable value is false.

At conversion time `convert` uses trusted producer tags and the
compatibility check. If the old executable has already disappeared,
`fromValues` compares admitted results with current results instead.
`fromValues_eq` proves the same conversion for either producer.
This requires the old results to belong to the promised family. An
arbitrary third producer or corrupted receipt can break the inversion
rule. If tags survive alone and their meaning has been lost, a decoder
cannot infer an arbitrary missing rule from a tag.

| Retained evidence besides key and input | Required reader knowledge | Work on a historical hit |
| --- | --- | --- |
| Full incompatible lists as in #1039 | Interpretations of values and current rule for omitted lists | Read the stored list directly on an incompatible retry |
| Actual differing answers | Locations or a rule grouping equal uses, plus current rule for other answers | Merge overrides into the expected rows. In this example a single saved binding can serve all named uses |
| Producer tag | Both evaluators or another way to reconstruct both | Run the indicated producer |
| Difference flag | Current evaluator, tag order and the named-literal inversion rule | One current lookup for all named uses and a pass over tags and values when set |

The reader also needs the unchanged discovery, packet, lowering and
diagnostic rules. The change only affects resolution. No first-match
lookup is needed by `recover`. In the [sixteen-use case](../../Examples/StyleEvidenceCases.lean)
on 64 bindings, checking the two rules once costs 1 first-match probe
and 64 last-match probes. Conversion from admitted values needs 64
last-match probes and a list comparison. The flag saves the 16 retained
resolution cells. It moves 64 name probes to each live retry or read
and reconstructs 16 values. Inversion processes another 16 pairs. The
old retained override used zero name probes at retry. These are logical
counts, excluding memory layout, input traversal and runtime costs.

## Continuing after conversion

`Evidence.deliver` checks shared metadata before history lookup. It
uses the stored code only for an exact key and input match. Other
offers require current values, including offers that might conflict.
It compares the offered values before calling the ordinary submission
operation. This implementation repeats the key search on successful
validation and can repeat a full capture comparison on a hit. The
earlier checker carries the lookup result through submission. Direct
historical reads look up and decode just one entry. No operation needs
to decode the entire archive.

`deliver_eq` reuses [history interpretation](../../Applications/Durability/History.lean)
for any decoder whose fresh code reconstructs current results.
`history` and `read_history` preserve the exact decision stream, decoded
book and final read at every key. `switch` and `reports` instantiate
this for any mix of first- and last-match commitments. The experiment
assumes one serialized owner, trusted stopped conversion, fixed current
semantics and an intact archive. There is no concurrent upgrade or
rollback protocol.

The mixed trace starts with flags `[false,true,false]`. Two keys for
the same spelling and scope return different literals with the same
warning at byte zero. A fresh request interrupted after commit adds a
false flag and replays on retry. The final flags are
`[false,true,false,false]`.

## A second independent decision

A constant theme can resolve to a branch with two equal arms or to
the corresponding literal. Lowering already folds that branch.
`same_blocks` proves equality of all emitted blocks under this second
change. The packet still carries the distinct resolutions.

Use a named operation under opposite first and last bindings and a
theme with both arms true. Each column retries the packet from the
indicated producer. Every off-diagonal entry is a content refusal.

| Committed rule | Compiled literals | First, branch | First, folded | Last, branch | Last, folded |
| --- | --- | --- | --- | --- | --- |
| First, branch | false, true | replay | refuse | refuse | refuse |
| First, folded | false, true | refuse | replay | refuse | refuse |
| Last, branch | true, true | refuse | refuse | replay | refuse |
| Last, folded | true, true | refuse | refuse | refuse | replay |

All four diagnostic lists are empty. `four` proves that any sufficient
code here must be injective. `no_single_bit` rules out every Boolean
encoding. `recoverTwo_eq` attains the four states with a pair of flags
and a reader that knows both transformations. The second flag is
allowed to be redundant on other inputs.

## Replay

From the development shell run

```sh
lake build Examples.StyleEvidenceCases
lake env lean --stdin <<'LEAN'
import Examples.StyleEvidenceCases
open StyleRepair.Publication Evidence Evolution Remote
#eval (check deep, (shared deep).2, residual deep true, (recover deep true).length)
#eval bits.map (·.payload.2)
#eval resumed.1
#eval resumed.2.map (·.payload.2)
#eval (Evidence.read recover resumed.2 newUse.key, Evidence.read recover resumed.2 fresh.key)
#eval table
#eval (fromValues (keep newUse (oldPacket.rows.map Prod.snd))).payload.2
LEAN
```
