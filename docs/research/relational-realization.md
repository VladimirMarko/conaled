# Executing relationally certified interval computations

Issue [#790](https://github.com/VladimirMarko/conaled/issues/790) adds
[`SquareKit.RelationalRealization`](../../SquareKit/RelationalRealization.lean).
The maintained adapter selects the implementation function of a complete
`Relational.RelSquare` using the existing `ExecutableRealization.Realization`.
Its mathematical model is erased; its runtime value is an ordinary function.

## Contract and existing client

The client is
[`Applications.Intervals.HigherOrder`](../../Applications/Intervals/HigherOrder.lean).
Its base relation remains `Contains I x`, meaning `I.lo ≤ x ∧ x ≤ I.hi` over
rationals. A represented function satisfies

```text
∀ I x, Contains I x → Contains (F I) (f x).
```

The source compiler theorem still covers every term, every related environment,
and every related function argument. Reversed intervals have no related points;
there is no added well-formedness restriction. Endpoints use exact rational
arithmetic, without a floating-point rounding claim.

[`Examples.RelationalRealization`](../../Examples/RelationalRealization.lean)
composes the existing captured lambda `λ x. x*x+c` with the existing higher-order
iterator `λ f x. f (f x)`. The result encloses
`(x*x+c)*(x*x+c)+c` for **every** `c` in the captured interval and `x` in the
argument interval. The runtime representation of a returned function is an
ordinary interval function. The caller supplies no decoder from an interval
function to a rational function.

The chosen semantic maps use `Classical.choose`, with checked equality to the
original meanings. These definitions have no executable implementation supplied
to the Lean compiler. Their erasure is tested by executing compositions and
rejecting definitions that demand the same maps as runtime data. This is a
compiler relevance test, not a theorem that the extensionally equal arithmetic
function is uncomputable.

## Three presentations of the same computation

| Presentation | Caller data and proof | Recovery and execution |
|---|---|---|
| Erased `Top A B` | `ofMaps` takes the existing runtime map, an erased semantic map, and the original preservation proof. Horizontal composition and relational pasting reuse this evidence. | `recover` retains both maps and the complete relation contract. The runtime caller selects `.value`. |
| Staged `Indexed f` | The complete square is the index. The record holds a runtime map and equality to `f.impl`. Macro-inlined composition/pasting exposes the irrelevant indices before compilation. | `toTop`, `recover_indexed`, `indexed_roundtrip`, and the composition/pasting bridges recover the same full square. The caller must carry its index. |
| Direct `STLCRelations` | Use the existing `HigherOrder.compile` and project `.impl`; use `compile_contains` for correctness. | This is already executable for the original interval primitives. A `RelSquare` itself stores `.spec` as data; packaging an additional noncomputable semantic map directly is rejected. |

`selected_eq_direct`, `indexed_eq_selected`, and `indexed_full_recovery` check
the caller comparison. The implementation comes from the existing compiler in
all three cases. No duplicate interval algorithm, compiler, or per-program
extraction rewrite is maintained.

`selected` works for every source term; `closed` handles every closed
function term using the same generic compiler theorem. The higher-order
iterator needs no special extraction certificate. Generated C still calls the
original interval compiler and projects its implementation field. That compiler
can construct its original computable semantic closures during setup. The new
erased choice maps are absent from execution; this adapter does not claim to
eliminate all setup allocations inside the existing compiler.

Retain the erased adapter for compositions whose semantic maps must stay
available mathematically while only the implementation executes. Retain direct
STLC callers for ordinary existing interval programs. Indexed packaging is a
checked alternative when the caller already has a useful square index; it does
not justify migrating all relational clients.

## Composition and equality

Horizontal identity, composition, and associativity recover the existing
relational category laws. Recovery and retain are inverse on whole squares and
realizations. Equality here includes the semantic function on **all** semantic
inputs, not just the inputs admitted by the relation.

Vertical composition reuses `Relational.existentialSquare`:

```text
CompRel R P r s := ∃ middle, R r middle ∧ P middle s.
```

The upper semantic map must agree pointwise with the lower implementation map.
The lower square supplies preservation for its own relations. These are
sufficient, explicit pasting obligations; the adapter does not infer them from
output enclosure. The runtime value of a pasted realization is the upper
implementation. The lower maps remain erased mathematical data.

`vertical_assoc` reuses the existing existential reassociation theorem.
The nested existential predicates agree by logical equivalence. After
`transportRelations` along that equivalence, the entire recovered squares agree.
`vertical_identity` and `identity_vertical` similarly transport the right and
left identity relations.
`interchange` checks compatible horizontal and vertical pasting.

The interval example makes two successive changes through `≤`: the first lower
square has maps `x+1` and `x+2`; the next has maps `x+2` and `x+3`. Their
noncomputable presentations agree on the shared edge. The resulting quantified
contract retains both existential intermediates. `wrong_middle_rejected`
rejects pasting `x+1` directly above `x+2`.

Observational equality is weaker than whole-model equality.
`observation_is_not_whole_model` supplies the same constant interval
implementation with two distinct, valid semantic constant maps. Neither the
runtime function nor relational preservation determines the complete model.

## Witness data and the exact-decoder obstruction

`Relational.witness A` stores `{p : A.R × A.S // A.Rel p.1 p.2}`. Only the proof
is automatically irrelevant. Its semantic component `p.2` is runtime data.
`witnessSquare f` computes both `f.impl p.1` and `f.spec p.2`.

The selected representation observation is justified by `witness_observation`.
`retainWitness` retains the selected pair in an erased model; `mapWitness`
composes that observation using the existing witness functor's composition law.
The particular semantic input and output remain logically recoverable from that
erased model. Recovering them as runtime data requires further executable
evidence. A full executable witness example, `fullWitnessNeg`, explicitly
consumes the semantic point as well as its interval.

The same `unitBox` contains both `0` and `1`, while both `unitBox` and
`singleton 0` contain `0`. Thus this relation is neither functional nor
injective. `no_exact_decoder` disproves any function satisfying
`Contains I x → decode I = x` for all inputs. Selecting one point would weaken
the original quantified guarantee.

`no_full_witness_recovery` disproves even noncomputable recovery of every
selected witness from its interval projection. The counterexample has two
different selected semantic values with the same interval. This does not
contradict logical recovery from an erased *complete* model.

## Reproducing execution evidence

Run in the pinned development shell:

```sh
direnv exec . lake build Examples.RelationalRealization
direnv exec . python3 scripts/test-relational-realization.py /tmp/opencode/relational-artifacts
```

The artifact directory must be new. The script:

* checks interpreter and native results for erased, indexed and direct callers
  on two command-line inputs;
* executes both relational-pasting callers, the selected witness observation,
  and two full witnesses with different semantic points;
* requires compiler rejection when demanding recovered semantics, a full
  witness using that recovery, or an ordinary square containing `chosen`;
* emits and retains generated C, checks selected exports and absence of calls
  to the erased noncomputable maps, compiles copies of dependency C into the
  artifact directory, and links an actual native executable;
* records commands, exit codes, source/artifact hashes, toolchain, and timings.

For captured bounds `[1,2]` and input `[-1,2]`, all three callers return
`[-5,38]`. With captured bounds `[0,1]` they return `[-10,26]`.
These are interval computations, not exact image-set equality. For example,
the first multiplication admits dependency loss when the same input is used
twice.

Compilation time, interpreter startup/run time, native startup/run time, and
native C compilation/link time are recorded separately. These short executions
do not establish a speed ranking. No modeled cost or asymptotic improvement is
claimed. Author/setup costs consist of the primitive realization certificate,
the shared adapter laws, and optional indexed bookkeeping; no independent author
trial or author-time measurement was performed. Existing direct callers remain
the lower-setup route when their whole square already executes.

Integrated build, source coverage, and exhaustive axiom audit remain required
for acceptance. The focused executable test does not replace them.

## Scope and follow-up

This adapter selects observations of supplied relational squares. It does not
automatically extract arbitrary noncomputable Lean programs or recover erased
semantic witnesses for stronger observers. It preserves the existing higher-order
STLC relation rather than narrowing the client to first order.

The shared contracts need no changes. Broader ordinary author syntax and
observation-directed lowering remain with [#36](https://github.com/VladimirMarko/conaled/issues/36);
preservation-family integration remains with [#235](https://github.com/VladimirMarko/conaled/issues/235);
admission of new observations and their required evidence remains with
[#481](https://github.com/VladimirMarko/conaled/issues/481). No blanket migration
or new extraction axiom follows from this example.
