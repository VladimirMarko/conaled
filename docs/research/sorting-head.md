# First-maximum selection and stable sorting followed by head

[`Applications.Sorting.Head`](../../Applications/Sorting/Head.lean) supplies
two executable realizations: descending stable sorting and optional head,
plus a direct selector for their derived observation. The sorting model contains
an actual noncomputable specification.
[`Examples.SortingHead`](../../Examples/SortingHead.lean) checks clients with
generic record payloads and a nonidentity representation.

## Author-facing client

For a standalone first-maximal-record query, use the single-pass `select`:

```lean
import Applications.Sorting.Head

open Applications.Sorting.Head

def pick (xs : List (Int × String)) : Option (Int × String) :=
  select (fun r => r.1) id xs

#eval pick [(2, "low"), (5, "first"), (5, "second")]
-- some (5, "first")
```

Keep the sorting route when the full sorted list is useful. Its composition
demonstration remains executable:

```lean
def selected :=
  pipeline (fun r : Int × String => r.1) id

def pickViaSort (xs : List (Int × String)) : Option (Int × String) :=
  selected.value xs

example (xs : List (Int × String)) : pick xs = pickViaSort xs :=
  select_eq_run (fun r : Int × String => r.1) id xs
```

`pipeline` is `horizontal (optionalHead decode) (sorting key decode)` from
the adopted `SquareKit.ExecutableRealization` API. The runner projects and
applies its value. There is no second composite implementation, extraction
theorem needed to make the runner compile, or new compiler rule.
To retain and reuse the full sorted list, obtain `(sorting key decode).value xs`
once and use that list, including its `head?`, for subsequent observations.

For direct selection, use `select_spec` for correctness after decoding and
`select_representation_spec` for the original represented records.
`select_eq_run` proves equality of the entire selected record with the composed
runner. `select_decode` connects it to the same choice-defined mathematical
observation. The sorting route retains `run_spec` for correctness after decoding and
`run_representation_spec` for correctness on the original represented records.
Both `select_eq_none_iff` and `run_eq_none_iff` state that the result is `none`
exactly when the input is
empty. `run_eq_some_spec` gives membership, maximal key, and the tie rule.
Authors supply a key function and decoder; neither record ordering, record
equality, decoder injectivity nor an assumed sorting-correctness theorem is
required. The key function and decoder must themselves be executable for a
compiled client. The supplied concrete instances meet that requirement.

## Mathematical contract

`DescendingStable key xs ys` uses the existing independent contract
`StableSort (fun x => -key x) xs ys`. It says:

* the output is descending in the original integer keys;
* it is a permutation of the complete input records;
* filtering either list at any one key gives the same ordered record list.

`descendingStable_existsUnique` proves existence using the existing proved
merge sort and uniqueness using `StableSort.unique`. `mathematicalSort` then
uses `Classical.choose` on that existence theorem. Its definition does not
select an algorithm. The executable component uses
`DecodedInsertion.sort`, whose stable-sort proof discharges the component's
commutation law. The choice specification and insertion implementation agree
because they satisfy the same independent contract.

`FirstMaximum key xs result` says `xs = []` for `none`. For `some a`, it says
`a ∈ xs`, every input key is at most `key a`, and the first input record with
key `key a` is `a`. The proof obtains this from the stable sorted list, then
uses the composed square's commutation law for the decoded runner. The
representation-level theorem additionally retains the original represented
record, including data the decoder discards.

The checked `sorted_permutation_does_not_fix_ties` counterexample reverses two
distinct maximal-key records. Both sortedness and permutation hold, but the
head changes and stability fails. No uniqueness claim relies on sortedness and
permutation alone. No weaker key-only observation substitutes for full-record
stability.

## Direct implementation and checked work

`select` reuses `Optimization.Thinning.argmin` on negated decoded keys. This
existing selector makes one recursive pass, choosing the earlier record when
keys tie. Its positional `FirstMinimum` theorem supplies the input-order
certificate. The bridge to `FirstMaximum`, together with
`FirstMaximum.unique`, proves agreement with the sort-derived observation
without executing or duplicating the sort.

[`Resources.SortingHead`](../../Applications/Resources/SortingHead.lean)
instruments that recurrence with its actual selected value and two counters.
`selectMeasured_value` and `selectMeasured_select` prove that the value is the
shared selector's result. For input length `n`, `selectMeasured_work` proves
exactly `n` input-cons visits and `n - 1` key comparisons, where natural
subtraction gives zero on empty input. The implementation recurses through the
tail and compares on return; its continuation stack can grow with input length.

`measuredSorting_head` connects the existing branch-based insertion work model
to the retained sorting/head runner. Optional head needs no key comparison.
Under this shared comparison tariff, `comparisons_le_sorting` proves that direct
selection never uses more comparisons. On strictly increasing decoded keys,
insertion takes `n * (n - 1) / 2` comparisons; the saving is strict for `n ≥ 3`.
Equal-key inputs can take the same `n - 1` comparisons in both routes, as the
checked `tied_comparisons_equal` example shows.

One comparison charges one ordered-key test. Key and decoder evaluation,
integer bit complexity, allocations, stack management and printing are outside
this tariff. These are source-level cost theorems, not machine-performance
measurements. They justify recommending direct selection for the standalone
observer; they do not predict a wall-clock speedup for every environment.

## Execution and artifact evidence

From the pinned development environment:

```sh
direnv exec . lake build Examples.SortingHead
direnv exec . lake env lean --run scripts/run-sorting-head.lean 5
direnv exec . python3 scripts/test-sorting-head.py /tmp/opencode/sorting-head-evidence
```

The evidence directory must be new. The script executes both routes on empty,
singleton, duplicate, equal-key distinct-record and represented inputs. It runs
the same driver through `lean --run` and a native binary for runtime arguments `5`,
`-2` and `-8`; the last makes the earlier key `-3` win instead. The represented
input discards cache tags and subtracts ten from stored keys. It selects tag
`17`, stored key `15`, decoded key `5`, and payload `"first"`, ahead of later
equal-key records.

Both routes also process an increasing-key prefix `0` through `255`, followed
by two distinct records at key `256`. They select payload `"first"` from the
258-record input. The instrumented selector reports 257 comparisons and 258
visits; the existing insertion model reports 33,153 comparisons. The formal
`direct_adversarial`, `sorted_adversarial` and `adversarial_direct_work` results
cover this family for every prefix length.

The script also retains a compiler rejection when the choice-defined
`mathematicalSort` is demanded at runtime. It emits C and checks the application,
resource, example and realization modules for the absence of `Erased.out`, choice and
the mathematical sort/model. It checks that the sorting, head, composition and
runner symbols remain. It also inspects the direct selector's exported body and
specialized argmin worker for absence of sorting calls, then compiles copied
dependency C sources and links the actual binary. Dependency caches are read
only by this native build.
Logs, source and artifact hashes, generated C, binary and timings are retained.
These compiler checks are evidence for the pinned Lean toolchain, not a general
extraction theorem.

Author setup for standalone selection is a supplied key/decoder and `select`;
the composition route uses the two library component contracts, one horizontal
composition and value projection. Component proofs are maintained in the
library. `timings.json` separates focused Lean build,
interpreter invocation, C emission, individual C compilation, linking and native
process execution. Interpreter timings include elaboration/startup, and native
timings include startup and printing; neither is a sorting benchmark. The
modeled comparison/visit theorems above are separate from these process timings.

The integrated build and exhaustive axiom audit remain required for acceptance.
The example is imported by `SquareApplications.lean`. This bounded client uses
the current preservation API without changing existing clients or their
hypotheses. Wider author-language, preservation and admission work remains with
[#36](https://github.com/VladimirMarko/conaled/issues/36),
[#235](https://github.com/VladimirMarko/conaled/issues/235) and
[#481](https://github.com/VladimirMarko/conaled/issues/481);
[#791](https://github.com/VladimirMarko/conaled/issues/791) owns this client.
