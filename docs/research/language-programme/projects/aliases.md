# Choosing operations at an authored state type

Keep the current definition for Growth. For an individual use, bind a
local with the type at which Lean should find the operation. For repeated
use, select a named operation before entering the client's scope. Both
work without changing the author language. Treating every type definition
as an abbreviation would change the meaning of some existing clients.

## Reproduce

Run `bash experiments/expressions/aliases/replay.sh` in the repository
shell. This compares two separate Lean environments. The first uses the
[Growth project](../../../../experiments/expressions/codata/Growth.forms)
exactly as emitted. In a fresh copy the script replaces just
`def user_State` with `abbrev user_State`. Project replay accepts the
first and rejects the copy with `stale translation`. The script then
checks the copy directly with Lean as a hypothetical alternative.
No admission rule changes. The two directories have the same module names.
Use one at a time.

To check a consumer separately, let `out` be the printed evidence
directory and run the following for either choice of `mode`.

```sh
mode=original
lake env bash -ec '
  cd "$1/$2"
  export LEAN_PATH="$PWD:$1:$LEAN_PATH"
  lean -j1 -EhasSorry Clients.lean
' _ "$out" "$mode"
```

## Two clients

1. **Compare and print a prefix.** The [minimal input](../../../../experiments/expressions/aliases/Minimal.in)
   reproduces the two failures with only Init. Pair eta checks. The
   separate version with expression ascriptions still fails.
   [Automatic](../../../../experiments/expressions/aliases/Automatic.lean)
   gets the same missing BEq and Repr at the generated type. It works
   with the abbreviation. [Clients](../../../../experiments/expressions/aliases/Clients.lean)
   gives each local a list of raw pairs as its declared type. The resulting
   comparison and display functions agree by reflexivity with named
   operations selected earlier. [Shared](../../../../experiments/expressions/aliases/Shared.lean)
   proves the automatic versions give the same functions in the
   abbreviation experiment.
2. **Choose a coordinate.** [Views](../../../../experiments/expressions/aliases/Views.lean)
   provides a first-coordinate instance for raw pairs. The client adds a
   higher priority local second-coordinate instance for the state. Its
   state observer always selects the second. The raw observer defined
   inside the same scope selects the first with the current emission and
   the second with the abbreviation. [Separate](../../../../experiments/expressions/aliases/Separate.lean)
   and Shared prove these policies for all pairs. The previously compiled
   observer keeps selecting the first in both cases. A definition here
   gives useful separation during instance search. It does not enforce an
   abstract representation or prevent deliberate conversion.

Both runs recheck the [independent arithmetic](../../../../experiments/expressions/codata/ChangedCheck.lean)
after the transition change. For any valid index into an actual result,
`point` transports that index into the expected list via its length
equality. `List.get_of_eq` applies directly to the installed proof.
The successful dependent use and the failed instance searches coexist.

## Evidence and costs

[Inspect](../../../../experiments/expressions/aliases/Inspect.lean)
records the direct constants in each type and value using the graph
emitter's dependency function. The replay compares all nine printed
entries. Only `AliasClients.ambient` changes, from `PairViews.left` to
`AliasClients.right`. Even identical references for the three generated
roots checked here would omit the alias's reducibility. References alone
cannot certify a re-elaboration. A complete account of elaboration
dependencies and executable closure remains outside this probe.

Lean 4.35.0 reported these heartbeats per declaration in the two client
logs. These counts include elaboration and conversion together. They
exclude the provider definitions, separate proofs, imports and execution.
Treat them as observations at this revision.

| Declaration | Original | Abbreviation |
| --- | ---: | ---: |
| Local comparison | 32 | 32 |
| Local display | 29 | 29 |
| Call selected comparison | 16 | 16 |
| Call selected display | 12 | 12 |
| Raw coordinate in the local scope | 14 | 14 |
| Dependent coordinate proof | 42 | 42 |
| Automatic comparison | fails | 28 |
| Automatic display | fails | 26 |

Each local repair adds one typed binding. Selecting both operations costs
two direct calls, with one new provider for comparison and the existing
PairIO display. The raw coordinate costs one call either way. The equal
counts for that declaration conceal a change of behavior. Prefer the
named observer when raw pair semantics matter.
