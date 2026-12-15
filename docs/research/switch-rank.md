# One unknown switch in a capture journal

Fix the ordered journal of **committed** requests, including programs,
session and request IDs. Suppose the owner stopped accepting writes,
changed from first to last binding exactly once, then resumed. A cut
counts commits under the first rule. Either side can be empty. A lost
acknowledgment still counts as a commit. Exact retries must match the committed
answers. Fresh requests and different captures at occupied keys must
match the last-binding rule before submission.

Of the `n` requests let `m` be those where the ordered resolution lists
differ under the two rules. The least distinction needed about the cut
is **how many of those m requests precede it**. This rank has exactly
`m + 1` possibilities, including just one for an empty journal or full
agreement. The bound assumes unique keys and fixed captures. It says
nothing about the space to represent the captures or locate disagreements.

## What a reader can distinguish

[StyleArchive](../../Examples/StyleArchive.lean) observes every list of
typed attempts through `Remote.spec`, with the decisions in order and a
final display at any requested key. Empty lists include immediate reads.
For two books with the same ordered requests, `observe_iff` exposes every
difference in committed values. Pick a differing entry and submit its
exact packet from the first book. One value per operation makes this a
valid replay. The second book cannot replay that packet. Unique keys
matter because lookup could otherwise hide an entry. `Unique.history`
preserves this condition through arbitrary attempts, including conflicting
captures on occupied keys.

With independent producers, `unrestricted` reduces every assignment to
a Boolean word on the differing entries. Conversely `full_cons` realizes
each word by choosing the indicated producer there and either producer
elsewhere. For words of length `m`, `independent` says distinct words
always differ observably. This gives `2^m` possibilities.

[StyleSwitch](../../Examples/StyleSwitch.lean) restricts the word to a
prefix of first-rule choices followed by last-rule choices. `full_pattern`
recovers the original prefix and suffix of evaluated requests, including
compatible captures. Counting true bits recovers the rank. By
`observe_cut_iff`, cuts are indistinguishable exactly at equal rank.
`every_rank` supplies an actual cut within the journal for every rank up
to `m`. The definitions also saturate beyond the last record. `minimum`
states the lower bound for arbitrary evidence types. Whenever a code
identifies two cuts, it must identify only cuts of equal rank to preserve
observations, and that condition suffices.

## What the reader needs to know

The [per-capture reader](historical-evidence.md) can invert a named
Boolean answer when given the right flag. Before retiring the first
resolver, `align` marks every disagreement using `Evolution.check`.
This is trusted side information, constant across cuts. Given that guide
and a valid rank, `reconstruct` marks just the first rank-many disagreements
for inversion. It needs neither the cut nor the old resolver. The guide
and rank can then be dropped. `restore` gives exact equality after
decoding. `recovery` and `reads` transport this to all subsequent histories
and displays, even without unique keys. They include metadata rejection,
content comparison before conflict detection and both interruption points.
The decoder assumes its inputs are correct. It does not validate a claimed
migration history.

[Six captures](../../Examples/StyleSwitchCases.lean) differ at zero-based
positions 1 and 4. The two old packets give this table.

| Cut | Rank | Position 1 | Position 4 |
| --- | --- | --- | --- |
| 0, 1 | 0 | refused | refused |
| 2, 3, 4 | 1 | replayed | refused |
| 5, 6 | 2 | replayed | replayed |
| Independent choices only | — | refused | replayed |

Moving the first marker from position 1 to 0 leaves the count and
captures unchanged. At rank 1 the reader now refuses the old packet at
1. This shows why handing this reader only the count and rank loses
information it uses. An owner with the original resolution algorithm can
always recompute the alignment from the programs. An owner still holding
admitted values can instead use `Evidence.fromValues` to recover the
needed flags directly. Neither route requires guessing an unknown cut.

## Work and representation

| Retained alongside the requests | Work to answer historical requests |
| --- | --- |
| Cut among `n + 1` positions and both evaluators | Track position during lookup and run the selected evaluator. |
| Rank and a disagreement guide | Count marks, build the prefix word and traverse the guide once to expand flags, then use the flag reader. |
| One residual flag per request | Run the current shared resolver and, for a set flag, traverse operations and values together to invert named results. |
| Full answers | Retrieve ordered results directly. New commitments still require current evaluation. |

The guide here contains a Boolean at every entry. A list of exceptional
positions would also need indices and a way to match them to captures.
The expansion is linear in journal length for a valid rank and materializes
the flags. Direct migration to residual flags avoids that expansion if the
owner can already compute them. A count of possible states gives no byte
saving by itself.

The executable example counts six binding visits to check the journal
for agreement, apart from scanning for named operations. The full book
holds eight result slots. Looking up positions 1 and 4 and missing on
the new key takes 2, 5 and 6 key tests respectively per search.
Recomputing the changed program under the last rule takes two binding
visits plus row work. Metadata checks, program equality and packet
comparison cost additional work. On accepted content the flag reader
searches again in `History.send`. Appending to this list copies the spine
and stores the capture with a false flag. No new historical choice or
rank update is needed. After an interruption before acknowledgment the
next attempt finds that entry and replays it. Concurrent migration,
rollback and durable encoding are outside this experiment.

## Replay

```sh
lake build Examples.StyleSwitchCases
lake env lean --stdin <<'LEAN'
import Examples.StyleSwitchCases
open StyleRepair.Publication Switch
#eval (List.range 7).map (rank records)
#eval (List.range 7).map (trials ∘ switched records)
#eval trials (full records [false,true])
#eval (retry guide, retry misplaced)
#eval run.1
#eval costs
LEAN
```
