# How many past coefficients does a stream need?

The changed pair uses only its last value to advance. Its running sum
also reads that pair, so deriving the two definitions separately saves
one pair twice. A direct loop could share the pair. The benefit of
this construction is that the second author need only explain how the
new definition reads the earlier row.

## Derivation

[The two scans](../../../../experiments/expressions/windows/Lags.lean)
start at depth zero. Delay increases depth, application passes it on and
zip takes the larger child bound. The first scan keeps only recursive
reads and the second only references. A zero reference bound still
permits reading the current row. Guardedness excludes same-tick recursive
reads. At the initial tick of a delay the evaluator uses its constant
and stops descending that path.

At time n a buffer of capacity k contains exactly min(n,k) entries,
newest first. Earlier tick i lives at n−1−i. The index argument in
`exact_tick` shows why padding can never supply a required value.
[Appending a definition](../../../../experiments/expressions/windows/Plan.lean)
requires a simulated earlier row, a guarded body with a fixed point,
local executable laws and an explicit selector correct for every used
reference at every index. Evaluate the earlier row first. Keep both
old buffers until the new value is available, then push and trim.
`ordered` returns a simulation of the extended row. Repeating it
builds a typed schedule without dynamically sorting definitions.
Parameter reads, any state in the earlier service and the unbounded
clock remain separate obligations. The installed bodies have no
parameters.

[Both schedules](../../../../experiments/expressions/windows/InstalledPlans.lean)
use the authored bodies and proofs from [the guarded study](guarded.md).
They start at (0,0) and use respectively (y,x+1) and (y+1,2x+1).
The last component sums earlier pairs strictly before the current
tick. `deliver` proves the ordered slice, exact final clock, preserved
invariant and one guarded step per reply. Its final invariant supplies
the premise for the next request, including an empty one.
[The metered step](../../../../experiments/expressions/windows/Price.lean)
erases to the same implementation. [Requests](../../../../experiments/expressions/windows/Requests.lean)
lift erasure to arbitrary chunks and check the separate absolute prefix
service against the installed changed entry.
The same measured request used by the ordered workloads has an exact
storage law. `bounded` preserves the nested buffer invariant from any
valid state with the specified lags. `Left.storage` and `Right.storage`
specialize it from initialization for every length. The first layer
keeps no earlier row and one pair after any positive request. The
second then keeps one earlier row and one sum.

[Controls](../../../../experiments/expressions/windows/Checks.lean)
change the delay and initialization. With seeds 7 and 11 the first
successor must be 8. Reading one tick back gives 12. Replacing the
first seed by zero gives 1. Adding current and preceding references
gives 7,2,7 while delaying both gives 14,0,4.

[Causality alone](../../../../experiments/expressions/windows/Limit.lean)
cannot justify this pass. Delay a stream read at half the index by
one tick. At tick 2k+3 the output first needs input k+1. Changing that
bit preserves every previous output and the last k inputs plus the
current one. This excludes recovery from these suffixes even with the
clock. Other state representations are a separate question.

## Work and live data

Use the [five source prices](delivery.md#source-cost-contract) in order
of service setups, evaluated nodes, primitive calls, list reads and
constructed cells. Add two static traversals per linked body when
installing the meter, six node visits for the pair and eight more for
the sum. The absolute service shares the meter across requests. Its
state resets every time. The chunk trial supplies a single initial
state outside the printed vectors, as do the long-delay trials for
both strategies. Lag scans are outside those vectors. The direct and
full-history baselines need no lag scans. This accounting treats the
fixed source and installed links as given.

For an absolute prefix of length n the window evaluates the body n
times, reads a previous pair max(n−1,0) times and constructs n history
cells. It builds n answer rows and maps away the unit component,
reading n rows and building n final answer cells. The direct update
builds only the latter. For requests 64 then 1 the prices are

| Strategy | Setups | Nodes | Calls | Reads | Cells |
| --- | ---: | ---: | ---: | ---: | ---: |
| Direct replay | 2 | 0 | 65 | 0 | 65 |
| Fresh full history | 2 | 191 | 65 | 6048 | 2146 |
| Retained history | 1 | 190 | 64 | 6177 | 2145 |
| Window replay | 2 | 191 | 65 | 128 | 195 |

Sixteen requests for the same 64 outputs cost 1024 calls in the
window and only 64 with retention. The ordered chunk client instead
continues from its previous tick. After 32 outputs across two
requests of 16 it used 219 visits, 95 calls, 93 list reads and 128
constructed cells. Each noninitial tick reads three saved cells.
This counts the total selector as one reference call.

At tick boundaries direct continuation needs a pair, full history
needs up to the longest requested prefix in pair slots and the
single window holds at most one pair plus the clock. Both ordered
schedules retain at most three slots (pair, earlier row containing
the same pair, sum), plus clock. `storage_after` gives the exact
per-layer lengths. The old and new buffers together use at most
twice these bounds during replacement. Include a current row and
temporary operands along a syntax path. The requests themselves
can use linear stack and output space. For example, mapping a
prefix can keep both n-cell lists live. Keeping all replies costs
their summed lengths. Counts ignore runtime sharing, tags, tuple
allocation and integer size. Even one slot can contain a natural
whose binary length grows linearly with the tick in Rapid.

For a delay of d initialized to one above a duplicated recursive
sum, each post-initialization tick inspects d delay nodes and reads
two entries at distance d. Saving copies up to d−1 previous cells.
For 64 outputs, d of 1, 8, 32 and 64 gives 128, 548, 1616 and 2144
cells respectively, including the 64 output rows. At 64 the window
ties full history and never reaches a recursive read. Neither trial
includes the reporting projection to numbers. The storage policy
is conservative. A comparison with initialized delay cells should
charge any early operand evaluation as well as storage.

## Replay

Run `bash experiments/expressions/delivery/replay.sh` first, then
`bash experiments/expressions/windows/replay.sh DIRECTORY` using
the directory after `Evidence in` from that run.
[Tariffs](../../../../experiments/expressions/windows/Tariffs.lean)
executes the comparison. [Independent predictions](../../../../experiments/expressions/windows/predict.py)
check the eight absolute workloads, eight ordered runs and four
delays. These source counts give no native timing guarantee.
