# Which uses need another lookup?

Reversing two catalogs makes all 50 selected occurrences in Cross
worth checking. Only four change declaration. In a later reversal
none change declaration, but keeping the old reads would miss a
subsequent insertion. This is why an incremental reader needs an
answer to two questions. What should the author see now? What could
invalidate that answer next?

## Replay

From the repository root run

```sh
direnv exec . lake build Examples.LexicalWork
probe=experiments/expressions/lexical
direnv exec . lake env python3 "$probe/test_lookup.py"
direnv exec . lake env python3 "$probe/lookup.py" Cross 4 33:38
direnv exec . lake env python3 "$probe/lookup.py" TapeExample 13 58:31
```

The [probe](../../experiments/expressions/lexical/lookup.py) returns JSON.
Use `PROJECT STATE LINE:COLUMN` for one occurrence. Give the start
of the token in the expanded source. State zero is initial. At Cross
state 4 the original selector still identifies Counter's `Bool.true`,
but the hypothetical lookup now follows local yes to zero. Its answer
is `Nat.zero`. Compared with state 3, the reads now include
`Tape.zero=-`. The command reports support, trace and recheck.
State 5 shows the effect of filling that absent entry. The filter
limits the output only. It runs the same replay and checks.

Omit both trailing arguments for the whole history.
The source positions in `uses` are one-based line, column and whole token
in the ordinary expanded file. Index `states[j].rows` by the zero-based
position in `uses`. Each row has the declaration or failure followed
by ordered key-value reads. A dash records absence. A successful label
gives group, module, declaration and catalog line. `selectors` maps the
spelling to line and column in the pick file, group, catalog line,
module and declaration. `changes` lists indices independently for each
projection. `answer` includes a failing name and reason on failure,
`provider` compares group, module and row, `support` compares sets of
read keys, `trace` compares complete ordered reads and `recheck` uses
the old support. These sets can overlap.

* [Cross.pick](../../experiments/expressions/groups/Cross.pick) at
  1:44 selects `yes` from Counter row 8. Its four uses in
  [Cross](../../experiments/expressions/guarded/Cross.forms#L33)
  are 33:38, 33:49, 40:36 and 40:47. Start with `Init/Bool.true`.
* [TapeExample.pick](../../experiments/expressions/groups/TapeExample.pick)
  at 1:16 selects `yes` from Tape row 3. Its uses in
  [TapeExample](../../experiments/expressions/draw/TapeExample.forms#L40)
  are 40:18 and 41:19. Start with `Init/Option.some`.
  At 58:31, `start` names `SingleDraw.start` through Interface.
  The last overlay edit switches to Steps, changing provider alone
  among answer, provider and support.

The [ordinary expander](../../experiments/expressions/groups/groups.py)
still validates all inventories before consuming selectors, checking
membership before duplicate selection. Selecting both meanings in one
project fails. An invalid unused catalog can also fail. Run this gate
on each file submission. The experiment admits each pinned body once,
requires byte reconstruction, and extracts matching tokens after the
selected block. The names have no competing binders in these two bodies.
This extraction and the translation to Lean are tested, outside the proof.
Changing source positions, declarations or selections requires new
validation and extraction. The lexical mask cannot bypass that cost.

## A separate ordered policy

On the admitted uses, start with the selected catalog first, then the
other. Check every initial answer against explicit qualified lookup.
Subsequent edits replace individual cells in a hypothetical environment,
leaving the files fixed. This neither changes Forms nor establishes
that an edited declaration is available, well typed or executable.
Lexical indirection here is separate from reduction, instance search
and the [installed implementation](language-programme/projects/importer.md).

Search a local cell first. On absence read the order and try providers
through the first present entry. An alias starts a new search from
local scope. A dangling or cyclic alias masks lower entries. Each name
costs one unit of fuel, testing exhaustion before cycle detection.
The driver allows eight names. The read list reports the path, including
negative attempts. The table also permits ill-sorted cells, with a
separate invalid result.

| Cross state | Observation |
|---|---|
| 1, 2 | Reverse and restore order. Only the four `yes` declarations change each time. |
| 3, 4 | Make local `yes` an alias for `zero`, then put Tape first. The result remains Counter's `Nat.zero`. The second lookup now consults absent Tape.zero. |
| 5, 6 | Insert Tape.zero as `Nat.succ`. Seven uses change, including three direct zero uses. Removing Counter.zero while masked rechecks none. |
| 7, 8, 9 | Redirect local zero to yes, then flag, then supply local flag. The first yes reports a cycle, a missing flag, then `Nat.zero`. |
| 10, 11, 12 | Remove both local redirects in sequence, then write the current order again. This last edit rechecks 50 with no trace changes. |
| 13 | Change Tape.start. Cross has no selected start uses. |

[Query](../../Applications/Incremental/Lookup.lean) pairs an answer
with actual reads. Agreement on those keys reproduces both. In
`Query.bind`, agreement on the concatenation reproduces the first
answer and so selects the same continuation. `Query.ofRuns` imports
terminating [coordinate protocols](../../Applications/Selection/CoordinateQueries.lean)
using replay and determinism. For one fixed query the condition is
also necessary for exact record equality. Every recorded value must
have come from its store. This converse in `Query.record_eq_iff`
would fail for answers alone, as the reversal at state 4 shows.
The direct combinators avoid replaying the whole transcript at
every decision.

Use [ordered repair](affected-keys.md) with a bit per cell, including
absent entries and the order. A leaf retains the whole record. An
internal summary keeps a first record reference, lengths and mask
union. A set bit sends repair into both children. A missing bit
lets repair skip the subtree. Every leaf there agrees on every old
read, so its mask remains valid. Slot collisions
only add conservative work. `history` proves the representation and
ordered records for any list of replacements from a valid cache. Apply
it to any prefix or branch from a retained state. In the
[client](../../Examples/Lexical.lean), `all_uses` identifies answers
with a fresh search using `findSome?`. The stale control retains the
old cache after an order change with identical output and exhibits the
wrong answer on insertion. The [driver](../../Examples/LexicalWork.lean)
compares every record with rebuilding and every result with fresh search
at every step, then checks the initial snapshot again.

## Work and retention

For these small projects, try a flat mask per distinct query in the
same scope. Treat a use as a reference to that shared row. This needs
fixed occurrence addresses and equivalent resolution environments.
The probe checks projecting the retained rows back to every position.
Different scopes can disagree even on the same token. Sharing by spelling
across the two projects would already get `yes` wrong.

| Setup and 13 edits | Fresh per use | Fresh shared | Shared flat | Flat per use | Tree per use |
|---|---:|---:|---:|---:|---:|
| Cross | 5922 | 3796 | 3323 | 5305 | 6712 |
| TapeExample | 5276 | 3374 | 2918 | 4399 | 4943 |

Sum `prices` over `states`. This tariff compares logical record
maintenance. Give each resolution one answer write and every read
two units for lookup and trace entry, including misses. Each shared
variant adds one indirection per use per state. A cached resolution
also sets one bit per recorded read and writes W mask words. Start with
all resolutions, then recompute the old readers of each edited key.
A flat index visits and tests every mask, two units per row per edit.
The tree visits and tests only reached nodes at that same price,
adding W word unions and one branch assembly per rebuilt join.
For n uses setup has n−1 joins and no mask tests. On edit `work`
reports visited nodes, refreshed leaves and rebuilt joins. The first
is twice the last plus one. The comparison charges same-value writes
without an equality filter.

Reserve one order bit and local, Counter and Tape slots for each
queried or extra spelling (including flag, start, zero and yes). That
gives 85 and 76 bits respectively, W = 2 in 64-bit words. Before
structure, addresses and records, masks alone take 16 bytes per row.
Cross uses 26 shared rows, 50 flat leaves or 99 tree nodes. TapeExample
uses 23, 44 or 87. With path sharing allow another mask per refreshed
leaf and rebuilt join for each retained successor. Flat prices assume
in-place updates for a single current view. Keeping a flat copy of each
version would add a full row array copy each time. Fresh lookup can
discard everything after reporting. All versions need their input
or a way to reconstruct it for branching.

On Cross state 6, the tree misses at the root for two units against
100 flat. On state 1 the tree visits 99 nodes and costs 1083 against
838 flat or 282 fresh shared. For the last TapeExample edit it reaches
only eleven nodes and costs 52 against 103 flat. Include the workload
mix when deciding whether to retain the tree. To enumerate every answer
add n row visits for a flat view or 2n−1 node visits for the tree each
time, plus the common trace output. Even the cheap root miss then
needs a full walk.

The tariff assumes supplied cell edits and interned addresses. The
same input admission, one edit installation per change and output
formatting are separate. It omits control flow, alias path tests,
allocation, equality, dictionary construction, and replay checks.
The executable uses lists for slot search, a chain of functional
updates and natural-number masks. The probe reconstructs flat costs
from the rechecked positions and shared costs from distinct spellings.
It also runs reference passes and instruments the old tree separately.
These prices predict neither elapsed time nor author savings.
