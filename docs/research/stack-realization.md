# Selected code from the existing StackMachine compiler

The completed [#782](https://github.com/VladimirMarko/conaled/issues/782) establishes
bounded adoption of [#781's selected-observation contract](executable-realization.md). The
[adapter](../../Applications/Stack/Realization.lean) generates typed stack code
through the existing first-order compiler. It needs no primitive interpreter to
construct that artifact. Execution remains a separate call to `StackMachine.run`
with an interpreter supplied by the caller.

## Artifact construction and execution

`compileCode t` calls `FirstOrderCompiler.compile` with the existing
`StackMachine.target`, instantiated at a singleton base and its canonical
primitive interpretation. `compile_code_independent` proves equality of the
selected `Program` family for **any** two base carriers and primitive meanings.
The result contains the same primitive symbols and the same typed instructions;
the singleton interpretation is a construction device, not an implementation of
the caller's primitive semantics. There is no second source compiler or opaque
host-function instruction.

`compileCode_correct` rewrites by that equality and applies the original
`StackMachine.compile_correct`. Its quantifiers retain every source context,
environment and typed stack tail. `compileCode_correct_of` additionally accepts
an executable primitive interpretation and pointwise agreement with the chosen
mathematical meaning. Primitive realization evidence is supplied once for the
vocabulary; no per-composite extraction theorem is required. Constructing a
finite program that names a primitive does not supply an implementation of it.

The [checked source client](../../Examples/StackRealization.lean) binds `x + 1`
and adds it to the original `x`. The mathematical interpreter uses
`Classical.choose`, with a proof that its output equals the explicitly supplied
interpreter. The source is written once. Erased and indexed selections execute
it at 40 to obtain 81; the arbitrary-tail theorem also applies to a nonempty tail
containing 99. Separately composed increment certificates execute to 42. The
instruction listing exposes the existing right-to-left pairing recipe, including
its push/pop operations. This is a first-order client under
[ADR 0006](../adr/0006-stack-machine.md), without closure conversion.

## Complete contracts and recovery

`CodeRealization meaning a b` specializes the generic observation package to
`Certified.code`. Its erased model is the complete original certificate:
polymorphic typed code, semantic function and correctness for **every** tail.
`retain`/`recover` have both logical round trips. `comp` selects program append,
recovers the original `Certified.comp`, and inherits the tail guarantee through
`correct_run`; the original composition already uses `run_append`.

`IndexedCode model` stores the same selected code and equality, with the entire
original certificate as its index. Its conversion to `CodeRealization` preserves
composition, and converting a realization through its recovered index returns
that realization. `stagedComp_eq` identifies staged and ordinary indexed
composition as Lean values. `compileRealization` and `IndexedCode.ofTerm` select
the same code from the same compiler result. Neither drops the semantic field
from the mathematical contract.

For a **fixed** primitive meaning, `Certified.eq_of_code_eq` proves that code
determines the entire certified package: correctness at the empty tail forces
the semantic function. `CodeRealization.eq_of_value_eq` lifts that uniqueness.
The two identity laws and associativity therefore establish equality of whole
realizations from the corresponding program equations. This logical uniqueness
does not make a noncomputable interpreter executable, nor does it recover erased
runtime values. Changing the primitive meaning changes this contract's parameter.

The promoted [generic interface](../../SquareKit/ExecutableRealization.lean)
and [direct-square examples](../../Examples/ExecutableRealization.lean) preserve
#781's arbitrary decoders, extensional middle-edge agreement, both logical round
trips, horizontal and vertical composition, units, associativities and
interchange. The upper edge selected by `Top` is an observation choice. In
vertical pasting the lower square, including its upper edge, is only needed
mathematically. Executing that middle edge later requires separate evidence.
Equal observations can still belong to different **generic** models, as the
retained Boolean separating example proves. That information-loss statement does
not contradict the fixed-meaning stack certificate's stronger uniqueness law.

All equalities above concern Lean mathematical packages, typed programs or
extensional functions, as stated by their types. They imply neither identical
machine code nor equal allocation, running time or other costs. The singleton
compiler route still constructs the existing certified target operations; this
trial does not establish that their intermediate semantic closures are free.

## Erased, indexed and staged callers

| Obligation | Direct squares | Stack compiler |
|---|---|---|
| Primitive/setup mathematics | Full squares over arbitrary decoders, commutation, selected executable values and their equalities. | Existing typed vocabulary/source term. Primitive execution and its correctness only when execution is requested. |
| One-time library machinery | Generic three-field realization, square composition/recovery/laws, indexed comparison and staged operations. | Singleton interpretation, code-independence proof, adapters and recovery/uniqueness laws. Existing compiler, primitive semantics proofs and arbitrary-tail theorem are reused. |
| Erased composite | One horizontal/vertical call, retaining the full square; middle-edge agreement for vertical pasting. | One `compileRealization` call for a term, or `CodeRealization.comp` for selected arrows. |
| Indexed composite | One staged indexed composition call over the same full square index. | One `IndexedCode.ofTerm` or `IndexedCode.stagedComp` call over the same full certificate index. |
| Execution | Project/apply the selected function; separately realize a newly demanded observation. | Project code, choose the interpreter, and call existing `run`. The correctness theorem consumes primitive agreement once. |
| Recurring proofs | No new extraction theorem for a composite. Mathematical specifications and middle-edge agreement remain caller obligations. | No new extraction theorem for a source term or composed code. Connecting a new source formula to an independent mathematical specification remains ordinary correctness work. |

Both erased and indexed presentations need staging at some Lean application
boundaries. The ordinary indexed composition control rejects its noncomputable
index. The ordinary erased `vertical` control also rejects a noncomputable
decoding argument. `stagedHorizontal`, `stagedIdentity`, `stagedVertical` and the
indexed staged composition expose the same constructors before relevance
checking, with checked equality to their ordinary definitions. These are library
operations, not per-program macros or unproved executable replacements.

The selected adoption is `compileCode` and its correctness theorem as the small
artifact-facing interface, with the erased and indexed adapters available when
a caller needs the full packaged model. The generic square interface earns its
separate place through direct-square laws and the complete-model comparison.
There is no blanket migration and no evidence here that erased packages are
universally preferable to indexed ones. A realization inhabitant is not a
compiler-success certificate. Rejection of a choice-based definition equal to
addition is a Lean packaging result, not a proof of mathematical noncomputability.

## Reproducible checks

Run in the pinned environment from a clean checkout:

```sh
direnv exec . scripts/check-stack-realization.sh
```

An optional argument names a new artifact directory. The harness builds the
public examples, checks exact negative diagnostics, executes with Lean, emits
and retains C, copies dependency C into the artifact directory, links a native
program, and checks its output against independent expected arithmetic values
and the typed instruction listing. It never writes native objects into the
shared dependency cache. Input/output hashes and selected function bodies are
retained with the complete C sources.

The negative controls distinguish demanded `Erased.out` on a square's middle
edge, demanded `Erased.out` on stack code, a noncomputable decoder at ordinary
vertical application, a demanded noncomputable primitive interpreter, and
ordinary indexed stack composition. Positive controls use supplied primitive
execution evidence, staged decoding and staged indexed composition. The original
[#781 harness](../../experiments/executable-realization/check.sh) remains intact
with its original controls and comparison evidence.

The new modules are imported through `SquareApplications`, so the normal
`./check.sh` build and exhaustive transitive-axiom audit cover their mathematical
declarations, including generated and private declarations. Native execution
and C inspection complement those checks; neither proves the Lean compiler or
runtime correct. C inspection verifies the absence of hidden-model/choice
symbols in the selected modules and retains the actual code-construction and
execution bodies. It does not claim a universal erasure theorem.

## Author trial and continuing scope

An independently allocated held-out caller passed the frozen interface trial
without API clarification or implementer-authored solution assistance. Its term
binds `(n+4,n)` and returns `(3*fst(bound),snd(bound))`; at 6 it obtains `(30,6)`
and preserves the nested tail `((17,23),(91,()))`. Both presentations recover the
same complete original certificate and reuse the arbitrary-tail theorem. Its
direct square uses a noncomputable decoder equal to `n+5`; staged erased and
indexed composition recover the same full square and yield 10 at 6.

The caller's mathematics is retained as `StackMachine.HeldOut` in the
[public examples](../../Examples/StackRealization.lean). Integration changed only
the namespace, removed the redundant import, standalone `main` and `#print axioms`
commands, and added a provenance comment. Its original source, four frozen
interface hashes, failed attempts and assistance report remain in the review
packet. The independent trial checked Lean execution and C emission; the separate
native harness subsequently executes the integrated caller too.

Caller-visible work remains: source variable indices and nested context pairs,
choosing staged square composition for a noncomputable decoder, and primitive
selection proofs through `Erased.out_mk`. An ordinary `def` hid the Nat carrier
from numeral inference; `noncomputable abbrev` exposed it without changing the
decoder contract. The erased primitive selection needed simplification where the
indexed constructor used `rfl`. Setup/import-path failures and both source
corrections were retained. There was no per-composite extraction proof. These
observations distinguish setup and recurring obligations; one successful caller
and source line counts do not establish general author productivity.

The separate [#783 result](executable-higher-order.md) now supplies recursive
executable function carriers for the existing simply typed compiler, with
captured environments, lambda and application. It does not extend this typed
stack backend to closure-converted code.

The held-out caller chose named staged operations but wrote no local staging
macro or repeated extraction proof. That bounded success does not settle the
stronger [ordinary-projection and composition requirement](../language-direction.md#computation-follows-the-observation-and-setting).
The retained application failures are concrete inputs to the
[setting-relative comparison and trials](setting-relative-computability.md).
[#235](https://github.com/VladimirMarko/conaled/issues/235) retains library and
full-contract assessment; [#36](https://github.com/VladimirMarko/conaled/issues/36)
owns author-language development and
[#481](https://github.com/VladimirMarko/conaled/issues/481) capability/admission.
Future explicit closure-code targets must retain arbitrary-tail preservation
where applicable and distinguish artifact construction from primitive execution.

[Measured-stack integration #789](https://github.com/VladimirMarko/conaled/issues/789) owns budget/cost composition;
[explicit closure code #797](https://github.com/VladimirMarko/conaled/issues/797) owns the separate higher-order code target.
[The observation prototype #793](https://github.com/VladimirMarko/conaled/issues/793) tests ordinary author syntax.
[Compatibility/author trials #794](https://github.com/VladimirMarko/conaled/issues/794) and
[runtime/maintenance trials #795](https://github.com/VladimirMarko/conaled/issues/795) own evidence for wider adoption.
