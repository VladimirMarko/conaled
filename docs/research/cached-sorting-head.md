# Cached first-maximum selection

For a standalone first maximum, choose direct `Head.select` or
`Applications.Sorting.Head.cachedSelect key decode xs`, from
`Applications.Sorting.CachedHead`, according to the workload. Both preserve the
same complete record. Cached selection evaluates each key once, but direct
selection skips scoring a singleton; the count comparison below and
[caller guidance](../realization-callers.md#head-only-selection-and-full-sort-reuse)
retain that distinction. If a client needs the entire descending
stable sort, use `Head.sorting` or `Head.insertion` and reuse the head of that
result. Computing a selector as well would repeat work.

`Head.select` remains available for existing clients. Its recursive-tail argmin
has the same result but reevaluates keys and retains recursive continuations.
`Head.run` still composes stable sorting and optional head.

## Record and realization contracts

The accumulator is an `Option (record × Int)`. `Cached.step` evaluates the
incoming combined key once, and `Cached.offer` replaces the accumulator only
when that key is strictly larger. An equal key keeps the earlier original
record, including fields discarded by the decoder.

`Cached.step_invariant` preserves both cache correctness and the existing
independent `FirstMaximum` predicate when appending one input to the processed
prefix. `Cached.foldl_invariant` covers an arbitrary valid initial prefix and
the remaining input. The public theorems are:

- `cachedSelect_representation_spec`: first maximum on complete runtime records.
- `cachedSelect_eq_fold`: exact equality to the original cached fold expression,
  for arbitrary keys, decoders and input lists.
- `cachedSelect_eq_select` and `cachedSelect_eq_run`: equality of the complete
  optional record, using the existing `FirstMaximum.unique`.
- `cachedSelect_decode` and `cachedSelect_spec`: the decoded observation is the
  head of the independent mathematical stable sort and satisfies its first
  maximum contract.
- `cachedSelection`: a `Top` realization retaining exactly the composed
  pipeline's erased square, with the cached executable function as its value.

No decoder injectivity, surjectivity, record equality, or record ordering is
required. `Examples.CachedSortingHead` includes a decoder that is neither
injective nor surjective, distinct tags with identical decoded records,
duplicates, all ties, both monotone orders, and empty/singleton cases. Its
deliberately wrong `lastOnTies` function violates `FirstMaximum` on three equal
keys with distinct payloads.

The mathematical sort, full stable-sort contract, and sorted-list realization
remain separate from the selector. Equality of their head observations does
not recover a complete sorted list from the selected record.

## Execution-linked resources

`Resources.CachedSortingHead.Machine` has three control states:

| State | Stored selection data | Next operation |
|---|---|---|
| `scan rest acc` | Optional winner and cached key | Evaluate the next combined key, or finish |
| `scored rest acc x k` | Winner/key and incoming record/key | Compare cached keys if a winner exists |
| `done output` | Optional selected record | Halt |

`transition` charges the operation where it occurs. `execute` is a fuelled
tail-recursive interpreter with cumulative `(key evaluations, comparisons)`
counters. It does not retain a list of past events.
`execute_scan` proves its exact final state and work from any accumulator.
Starting empty, `2n + 1` transitions reach `done`, `measured_value` erases to
`cachedSelect`, and `measured_work` gives exactly `(n, n - 1)`, with natural
subtraction covering `n = 0`.

`candidateSlots` counts two slots for an occupied winner and two transient
slots for the incoming record/key. `slots_bounded` and `execute_slots` bound
these by four at every intermediate state. The machine has no return-stack
component, so its continuation-slot count is zero. This is the register
machine's control-space contract; it is not a theorem about the Lean runtime,
the score callback, or a physical byte count.

Account separately for:

- **Input:** one cursor into the remaining list. The original input list and
  records take their own space; a caller may retain them.
- **Output:** one optional record. Its transitive data can be arbitrarily large.
- **Winner/key:** at most one retained record/key pair between iterations. The
  record and arbitrary-precision integer have no fixed byte-size bound.
- **Score execution:** one combined `key (decode x)` call per element, regardless
  of the work or temporary storage inside either function.
- **Integer work:** comparison cost depends on integer magnitude. This tariff
  does not charge bit operations, nor the old route's integer negations.
- **Instrumentation:** machine-state constructors, counters and fuel are
  accounting overhead. Natural counters are not fixed-size words in the model.
- **Backend:** closures, constructor allocation/reuse and reference counting
  remain even when the generated loop has no recursive continuation.

`oldMeasured` instruments the old argmin recurrence and proves
`(2 * (n - 1), n - 1)`. In particular, the old singleton evaluates no key,
whereas cached selection evaluates one. `sortingMeasured` reuses insertion's
existing branch-based trace, charging two combined-key evaluations per
comparison. If insertion makes `c` comparisons, this tariff is `(2c, c)`;
optional head adds neither operation.

## Reproducing backend evidence

```sh
direnv exec . lake build Examples.CachedSortingHead
direnv exec . python3 scripts/test-cached-sorting-head.py /tmp/opencode/cached-head-evidence
```

Use a new artifact directory. The test records source hashes, generated C
hashes, compiler/platform information, commands, results and elapsed times. It
copies generated dependency C into the artifact directory before compiling;
shared dependency outputs are only read.

The interpreter and native executable compare old, cached and composed outputs
against literal expected complete records on eight cases, including a `2^100`
integer. They also check the measured executions and reject a last-on-ties
mutation with `expected 17:15 ... new=99:15`. The native large case constructs
one million increasing tagged records at runtime and checks the final record,
under a 1 MiB process stack limit with `LEAN_MAIN_USE_THREAD=0`. This setting is
essential: Lean 4.35 normally runs `main` on a new thread with its own stack
size, so `RLIMIT_STACK` alone does not constrain the selection stack. See the
pinned runtime's
[`run_with_thread_stack`](https://github.com/leanprover/lean4/blob/v4.35.0/src/runtime/thread.cpp).
A separate old-selector run probes the same limit; its observed exit is
recorded without asserting a portable threshold.

On the 2026-12-08 x86-64 Linux run, both selectors completed a million records
with the default Lean main thread. With `LEAN_MAIN_USE_THREAD=0` and the 1 MiB
limit, cached selection returned the expected original record
`(999999, 1000009)`; the old selector aborted with `Stack overflow detected`.
This is a bounded backend observation, not a maximum supported input size or
a guarantee for arbitrary score callbacks.

The artifact checks inspect the generated cached fold worker for a back-edge
`goto _start` and absence of a recursive self-call. They inspect a single score
application in `Cached.step`, a single cached integer comparison in `offer`,
and absence of sorting, mathematical choice or erased-model recovery in the
selected execution path. These checks are pinned-compiler evidence, not a
verified Lean-to-C compiler theorem.

### Score-composition allocation

The original generic worker allocated a score-composition closure per
iteration. #810 places the unchanged fold behind `Cached.select score xs`, a
non-inlined score-only boundary. `cachedSelect` constructs `key ∘ decode` before
calling that boundary. `cachedSelect_eq_fold` proves exact equality to the
previous implementation. `measured_value` rewrites through this equation, so the
execution-linked score/comparison tariff and intermediate slot bounds still
apply. The composed `cachedSelection` model is unchanged.

The Lean 4.35 generated C has one `lean_alloc_closure` in
`cachedSelect___redArg`, before calling `Cached.select`. The latter's fold worker
passes the retained score to `Cached.step` and jumps back to `_start`; neither
the worker nor `step` constructs a closure. The composition callback applies
the decoder and then the key. `step` invokes it once per element.

| Effect in the generic emitted path | Previous cached fold | Score-only fold boundary |
|---|---|---|
| Score-composition closure site | In the nonempty loop branch | Once in selector setup |
| Empty input | No composition closure | One setup composition closure |
| Singleton | One score, no comparison | One score, no comparison |
| Combined score evaluations | `n` | `n` |
| Cached-key comparisons | `n - 1` | `n - 1` |
| Loop continuation | Back-edge | Back-edge |

These are emitted-code observations and formal tariffs, not a machine-wide
allocation or speed theorem. The non-inlining boundary adds a call; short
workloads need not improve. Avoiding singleton scoring remains a separate
tariff change owned by #812.

The accumulator's option/pair constructors still have allocation and
conditional reuse paths. Retained records, decoded results, large integer
objects, input construction, and reference-count operations contribute further
work and possible allocation. Each loop iteration retains the score reference
for its call. Result projection can allocate an optional record when reuse is
unavailable, and `cachedSelection` packaging still constructs a selected-function
closure and wrapper. The slot theorem does not imply constant total allocation
or constant physical memory.

The harness retains the pre-#810 fold as `baselineCached`, separately from the
older recursive `select`. Its non-inlined `genericCached` calls the public
selector with runtime-supplied key and decoder arguments. Artifact checks
require the baseline loop's composition allocation, the public setup closure,
and its absence from the new loop. This prevents an arithmetic-specialized
caller from hiding the motivating generic case.

Matched correctness cases use runtime seeds 0 and 17 to capture decoder offsets
and positive key scales. Both cached routes consume sizes 0, 1, 2, 64 and 4096
in both key orders and check the expected original record and `(n, n - 1)`
tariff. A noninjective absolute-value decoder also checks first raw-tag identity.
The existing literal cases, wrong-last-on-ties rejection, and million-record
main-thread stack probe remain in the same interpreter/native harness.

The [caller guide](../realization-callers.md#head-only-selection-and-full-sort-reuse)
keeps this head-only choice separate from sorting once for full-result reuse.

Timings are machine observations, separate from the formal tariffs. This
focused stack/behavior check supplies a matched correctness comparison, not a
matched performance comparison;
[The #795 targeted cost report](../../experiments/realization-costs/Decision.md)
records matched selection and completed small full-sort reuse blocks, including
regressions and incomplete cases. Its tracker records publication acceptance;
the accepted caller guidance makes no general speed claim.
