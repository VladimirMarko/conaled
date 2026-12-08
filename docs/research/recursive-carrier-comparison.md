# Recursive comparison of enriched and executable function carriers

[#796](https://github.com/VladimirMarko/conaled/issues/796) extends the
[executable higher-order adapter](executable-higher-order.md) with typed logical
conversions between the old and executable encodings. The implementation is in
[RecursiveCarrierComparison](../../SquareKit/RecursiveCarrierComparison.lean);
the [checked clients](../../Examples/RecursiveCarrierComparison.lean) reuse
existing source programs.

## Frozen client and contract

The selected old client is `CategoricalCompiler.lambdaExample`, interpreted by
`SquareCompiler.target` with
`Examples.ExecutableHigherOrder.originalPrimitives`. It captures a tagged natural
and returns an enriched function that adds the later argument. The existing
`ExecutableHigherOrder.twice` source accepts a represented function, captures it,
and returns another function. Neither source is copied or rewritten.
`Squares.evaluation` supplies the positive higher-order primitive test.

The old contract remains unchanged:

* The base decoder is arbitrary. It need not be injective, surjective or
  executable. Product and sum decoders act componentwise.
* Each enriched function contains a runtime function, a complete semantic
  function, and compatibility at every runtime input.
* Primitive correctness is the original exact decoder equation.
  `SquareCompiler.compile_commutes` and `compile_apply_commutes` still apply
  under their original hypotheses.
* Runtime tags are selected data, even when decoding forgets them. Semantic
  values outside the decoder's image also remain selected data.

The selected arithmetic decoder forgets a Boolean tag. A second execution uses
the existing choice-defined decoder. Non-surjective examples distinguish
complete semantic functions from observations of their applications.

## Logical equivalence

`comparison base a` recursively constructs an `EncodingEquiv` at every source
type. Its underlying Mathlib `Equiv` changes runtime carriers over the *same*
semantic carrier. Base and unit use identity, products and sums use component
equivalences, and arrows conjugate the runtime function:

```text
new.impl x = forward b (old.impl (backward a x))
new.spec   = old.spec
```

The reverse arrow map conjugates in the other direction and recovers the erased
semantic function logically. `backward_forward` and `forward_backward` recover
the entire represented value at arbitrary nested types. This includes both
functions and selected runtime tags; Lean proof irrelevance identifies the
compatibility certificates. These are typed equivalences, not equalities of
the old and new carrier types.

`decode_forward` and `decode_backward` preserve the complete decoded value.
At arrows this is equality of semantic functions on **all** semantic arguments,
not just the decoder image. `transport_curry` and `transport_evaluation` compare
complete realizations. `translation_laws` proves identity/composition behavior;
`translation_preserves` supplies every local source-operation law.
`compile_translate` then uses the existing `STLCNaturality.naturality` theorem.
There is no new compiler or induction over source programs.

`compile_forward` and `compile_backward` expose runtime selected-value recovery
for all source terms and contexts. Context extension is the product comparison,
including captured functions. `compile_subst` combines the existing
`Term.eval_subst` law with compiler preservation under its simultaneous
substitution environment obligation. Its conclusion is decoded equality;
it does not claim syntactic equality of substitutions or runtime equality
between independently chosen primitive packages.

## Two weaker observation contracts

`Observed` compares complete decoded values and forgets runtime representation
differences. It follows from exact forward conversion, supports evaluation, and
has a whole-compiler theorem requiring only the two original primitive
correctness packages. Two differently tagged naturals demonstrate why it cannot
recover selected runtime witnesses.

`Related` is the recursive application-only logical relation: base values have
equal decodings, units are related, products compare components, sums require
matching tags, and functions map related inputs to related outputs. Its curry
and evaluation laws are checked. `RelationalPrimitives` is the local admission
condition. A paired target and its two projection maps derive `compile_related`
through generic naturality. The arithmetic package discharges this condition;
`twice_related` exercises nested arrows without a per-program relational proof.

Application-only observation forgets off-image semantics. `OffImage` gives
equal runtime functions with distinct semantic values at 1, proves the
application relation, and rejects full semantic equality. Full conversion and
both round trips retain that distinction.

At higher-order inputs, application-only admissibility is **not implied** by
exact logical transport of an arbitrary old operation.
`HigherOrderControl.exact_not_relational` checks this boundary: the decoder has
image `{0, 2}`, and an enriched operation inspects its function argument at 1.
Related arguments can have different values there, and the operation makes the
difference observable. Thus the relational route has an additional admission
condition; it does not silently restrict the old compiler.

## Executable primitive evidence

`PrimitiveBridge Q` reuses `ExecutableRealization.Indexed`. For each old
primitive it supplies a runtime implementation on the new carriers and a proof
that it equals the runtime edge of the logically transported old square.
`bridgePrimitives` derives the new decoder correctness proof from this evidence
and the old contract. `compile_translate` preserves the complete selected square
and runtime function for every program using that bridge.

The supplied implementation must actually compile in the selected execution
setting. An inhabitant of `Indexed`, a noncomputable logical conversion, or an
existence theorem alone does not establish that fact. The retained execution
tests check Lean interpreter and linked native execution of the supplied
arithmetic and enriched-evaluation bridges. Semantic fields and conversion
proofs remain erased; no arbitrary executable function is used as a semantic
decoder.

`OffImage.inspector` is a valid old primitive that reads its argument's semantic
function at 1. `no_runtime_only_inspector` proves that no function of the
retained runtime edge alone realizes it on all selected witnesses.
`weakInspector` satisfies the original decoded semantic contract, but
`weak_not_exact` proves that it loses the selected runtime result. Compiler
negative tests separately reject executing logical transport, `Erased.out`,
and recursive recovery. This is a rejection for the stated retained runtime
observation, not a claim that no richer representation or supplied oracle could
implement the operation.

## Caller work and costs

The old client supplies its unchanged primitive package and source. The exact
adapter adds one implementation and one selected-edge equality per primitive.
For the arithmetic bridge these equalities are reflexive; enriched evaluation
also uses a reflexive realization proof. Programs then use the ordinary
`compileRealization` call. The selected client requires no duplicate runtime
source, extraction theorem, or nested-arrow comparison proof.

Library preparation includes the recursive equivalence, local preservation laws,
and paired relational target. The alternative observational route needs only
primitive decoder correctness; the application-only route instead needs
relational admission. These obligations support different guarantees.
The examples establish reuse, not a measured human-productivity advantage.

Compilation evidence records the toolchain, input hashes, native C dependency
closure and native build elapsed time. Runtime evidence consists of exact
outputs for two argument pairs. No wall-clock runtime benchmark, allocation
bound, modeled cost theorem, or equality of old/new costs is claimed. Native
dependency compilation is harness setup, not recurring client authoring work.

## Reproducing the focused evidence

```sh
direnv exec . experiments/recursive-carrier-comparison/check.sh
```

An optional argument selects a new artifact directory. The harness builds the
focused modules, checks three exact compiler rejection diagnostics, audits every
safe declaration originating in the two new modules (including private ones),
runs the interpreter, links generated C with `leanc -O2`, and compares native
and interpreter outputs with independently calculated expected results:

```text
captured=(12, true) twice=19 primitive=(12, true) decoder=12 left=10 right=21 let=98
captured=(11, true) twice=14 primitive=(11, true) decoder=11 left=10 right=21 let=98
```

The native dependency C files are read-only inputs. Objects and the executable
are produced in the artifact directory. The harness records selected generated
function bodies and rejects calls to erased semantic recovery and logical
conversion in the new generated modules. This is artifact evidence under the
pinned Lean compiler, not a proof of that compiler's implementation.
Integrated acceptance still requires the repository's full build/axiom audit
and independent Standards/Spec review.

Adopt the exact bridge for these clients with supplied realization evidence.
Keep the enriched compiler and weaker observational/relational routes available.
Dependent types, arbitrary semantic-inspecting executable primitives, explicit
closure-code lowering and operational cost comparisons remain outside this
simply typed adapter. Continuing preservation assessment belongs to
[#235](https://github.com/VladimirMarko/conaled/issues/235), source-language work
to [#36](https://github.com/VladimirMarko/conaled/issues/36), and realization
admission to [#481](https://github.com/VladimirMarko/conaled/issues/481).
