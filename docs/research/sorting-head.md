# Execute stable sorting followed by optional head

[`Applications.Sorting.Head`](../../Applications/Sorting/Head.lean) supplies
two executable realizations: descending stable sorting and optional head.
The sorting model contains an actual noncomputable specification.
[`Examples.SortingHead`](../../Examples/SortingHead.lean) checks clients with
generic record payloads and a nonidentity representation.

## Author-facing client

```lean
import Applications.Sorting.Head

open Applications.Sorting.Head

def selected :=
  pipeline (fun r : Int × String => r.1) id

def pick (xs : List (Int × String)) : Option (Int × String) :=
  selected.value xs

#eval pick [(2, "low"), (5, "first"), (5, "second")]
-- some (5, "first")
```

`pipeline` is `horizontal (optionalHead decode) (sorting key decode)` from
the adopted `SquareKit.ExecutableRealization` API. The runner projects and
applies its value. There is no second composite implementation, extraction
theorem needed to make the runner compile, or new compiler rule.

Use `run_spec` for correctness after decoding, or
`run_representation_spec` for correctness on the original represented records.
`run_eq_none_iff` states that the result is `none` exactly when the input is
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

## Execution and artifact evidence

From the pinned development environment:

```sh
direnv exec . lake build Examples.SortingHead
direnv exec . lake env lean --run scripts/run-sorting-head.lean 5
direnv exec . python3 scripts/test-sorting-head.py /tmp/opencode/sorting-head-evidence
```

The evidence directory must be new. The script checks empty, singleton,
duplicate, equal-key distinct-record and represented inputs. It runs the same
driver through `lean --run` and a native binary for runtime arguments `5`,
`-2` and `-8`; the last makes the earlier key `-3` win instead. The represented
input discards cache tags and subtracts ten from stored keys. It selects tag
`17`, stored key `15`, decoded key `5`, and payload `"first"`, ahead of later
equal-key records.

The script also retains a compiler rejection when the choice-defined
`mathematicalSort` is demanded at runtime. It emits C and checks the application,
example and realization modules for the absence of `Erased.out`, choice and
the mathematical sort/model. It checks that the sorting, head, composition and
runner symbols remain, then compiles copied dependency C sources and links the
actual binary. Dependency caches are read only by this native build.
Logs, source and artifact hashes, generated C, binary and timings are retained.
These compiler checks are evidence for the pinned Lean toolchain, not a general
extraction theorem.

Author setup consists of the supplied key/decoder, the two library component
contracts, one horizontal composition and value projection. Component proofs
are maintained in the library. `timings.json` separates focused Lean build,
interpreter invocation, C emission, individual C compilation, linking and native
process execution. Interpreter timings include elaboration/startup, and native
timings include startup and printing; neither is a sorting benchmark. There is
no new modeled-cost theorem or runtime speedup claim.

The integrated build and exhaustive axiom audit remain required for acceptance.
The example is imported by `SquareApplications.lean`. This bounded client uses
the current preservation API without changing existing clients or their
hypotheses. Wider author-language, preservation and admission work remains with
[#36](https://github.com/VladimirMarko/conaled/issues/36),
[#235](https://github.com/VladimirMarko/conaled/issues/235) and
[#481](https://github.com/VladimirMarko/conaled/issues/481);
[#791](https://github.com/VladimirMarko/conaled/issues/791) owns this client.
