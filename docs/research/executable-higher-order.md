# Executable higher-order squares

The completed [#783](https://github.com/VladimirMarko/conaled/issues/783) adds
a compatible execution route for the existing `CategoricalCompiler.Term` language. A compiled
term can return a function capturing runtime data, including another represented
function, while its semantic function and decoded environment remain erased.
The original [SquareCompiler](../../SquareCompiler.lean), its enriched
`Squares.FunctionRep`, and its arbitrary-decoder correctness theorems remain
unchanged. For current adoption choices, see the
[caller guide](../realization-callers.md#nested-closures-with-supplied-primitives).

The supported fragment is the whole existing simply typed language: base,
unit, product, sum and recursively nested function types; variables, lambda,
application, products, case, let and supplied primitives. This is a Lean closure
realization. It does not produce explicit closure-converted bytecode or claim
bounds on allocation, execution cost or code size.

## Represented values and required evidence

[ExecutableFunction](../../SquareKit/ExecutableFunction.lean) defines
`Function A B` with an executable `impl : A.R → B.R`, an erased semantic
function `spec : Erased (A.S → B.S)`, and the compatibility equation
`B.decode (impl x) = spec.out (A.decode x)` for every runtime input. Decoders
remain arbitrary. They need not be injective, surjective, invertible or
executable. Products and sums retain their existing componentwise decoding;
function decoding selects the erased semantic function logically.

[ExecutableSquareCompiler](../../SquareKit/ExecutableSquareCompiler.lean)
applies this representation recursively. Its `Primitives` package asks for a
runtime operation on the new carriers and the same exact decoder equation used
by the original compiler. Higher-order primitives must provide their compatible
function values, including erased semantic data. An existing enriched primitive
package cannot simply be passed as this different type. Neither a semantic
existence proof nor the old runtime function alone supplies executable code on
new recursively represented carriers.

The compiler target uses the shared
[executable realization](../../SquareKit/ExecutableRealization.lean) for arrows.
Its entire mathematical square is erased, with its runtime function selected.
At function values, erasure happens again inside the result carrier. This
addresses the nested data requirement identified in [#781's report](executable-realization.md).
The target calls the original `CategoricalCompiler.compile`; no source compiler
or evaluator is duplicated. Constructor staging exposes irrelevant representation
indices to Lean's compiler. Staging changes no mathematical claim and supplies
no algorithm for an arbitrary noncomputable primitive.

## Preservation and recovery

`compile_commutes` combines the retained arrow's correctness and commuting
square with the existing `compile_sound`. `compile_apply_commutes` then uses the
returned function's compatibility proof. `compile_lambda` identifies the
captured runtime environment: applying the returned closure to `x` runs the
body in `(ρ, x)`. These statements quantify over all source terms and supported
types, all runtime environments and arbitrary base decoders.

`original_agrees` and `original_apply_agrees` reuse
`SquareCompiler.compile_commutes` and `SquareCompiler.compile_apply_commutes`.
They compare decoded results of the two compilers under matching decoded
input environments and arguments, with each target's primitive correctness
package supplied. At function output types the former compares the entire
semantic function. This is stronger than a single selected application but is
not equality of the two different runtime carriers.

The recovery contracts are deliberately distinct:

| Map or law | Exact guarantee |
| --- | --- |
| `retain` and `Function.recover` | Both logical round trips with the original `FunctionRep A B` at the same representations `A` and `B`. Recovery includes both functions and compatibility. |
| `Function.asTop` and `ofTop` | Both round trips with the shared full-square realization, retaining the selected implementation and complete mathematical square. |
| `uncurry_curry`, `curry_uncurry` | Equality of complete Lean realizations, including their logical models and selected functions. Proof irrelevance identifies certificates. |
| `recover_curry` | Recovering the returned function equals the existing `Squares.curry` function object at the captured input. |
| `Function.comp`, identities and associativity | Both function arrows are preserved; `asTop_comp` connects composition to the shared square operation. |
| `curry_natural` | Changing the captured environment through an arbitrary compatible square agrees with composing after currying. |
| `Function.vertical` | The lower comparison may reuse the semantic function as its upper edge under explicit extensional agreement. The executable function stays the first function; `vertical_commutes` proves the composed decoder equation. |

`recover` uses `Erased.out` and is noncomputable. These logical round trips do
not reconstruct a semantic function from machine data. They also do not provide
an executable conversion of arbitrary old higher-order primitive operations to
the new recursive carriers. This module's whole-source adapter compares decoded
observations. The completed
[recursive carrier comparison #796](recursive-carrier-comparison.md) separately
supplies typed logical equivalences at every supported type and exact compiler
transport through supplied primitive bridges. Those bridges preserve selected
runtime tags as well as full off-image semantics; the logical backward map is
still noncomputable. The original compiler and its hypotheses remain available.

## Alternatives and caller work

| Presentation | Capabilities and obligations for these consumers |
| --- | --- |
| Existing enriched `FunctionRep` | Retains full semantics as runtime data. Existing lambda/application proofs and direct clients remain valid, but an irrelevant noncomputable semantic field can prevent execution of the complete returned value. |
| Explicit environment and body closure | Can retain an inspectable environment and separately executable body. It still needs semantic compatibility and enough logical data to recover the complete enriched object. These consumers need application and lexical capture, so a second closure-code language would add representation obligations without a required observation. |
| Erased semantic-function carrier | Retains full logical semantics with one runtime function and one compatibility proof. Lean constructs the ordinary closure and captures the runtime environment. This is the chosen carrier for the named compiler consumers. |
| Selected application through the shared `Top` | `Function.asTop` preserves the full model while selecting the same runtime function. For a single known function this remains a useful direct interface; it does not by itself interpret source lambda or recursively change returned function carriers. |
| Existing `STLCRelations` logical-relation compiler | Supports ordinary runtime functions with correctness for related inputs. It needs no chosen semantic function decoder, which is useful for relational consumers. Its application relation alone does not recover the complete enriched function object. No migration of those clients is proposed. |

The [checked clients](../../Examples/ExecutableHigherOrder.lean) use one runtime
implementation and one compatibility proof per arithmetic primitive. The direct
caller supplies the primitive addition realization to `curry`; the compiler
caller supplies a source term to `compileRealization`. Both then apply `.impl`
on the returned function. Repeated source programs need no extraction proof,
no per-term choice simplification theorem and no separately written runtime
program. Optional mathematical examples specialize the generic preservation
results to the source formula.

Compared with #781's selected-application baseline, library setup now includes
recursive value encoding, the categorical target and its local semantic laws,
plus nested carrier recovery. This additional setup supports returned functions
and source lambda capture. The original enriched target already carries similar
primitive and source obligations; its returned semantic field has the different
runtime relevance described above. The implementation does not establish a
universal productivity or performance advantage, or an advantage over every
staged indexed certificate. The separate frozen caller trial records usability
for its particular task and author.

## Independent caller trial

A separate author used the frozen public modules without reading the
implementation author's example or receiving solutions. The retained
`IndependentCaller` namespace captures a represented `n ↦ k*n+1` function and
a scalar, then computes `k*(s+x)+1` after receiving a later input. Two captures
produce 28 and 46. Checked negative cases exclude the reversed-order results
20 and 38. The quantified `result` theorem uses `compile_apply_commutes` and
covers both values of the forgotten input tag. The caller also instantiates
both complete logical function-recovery round trips.

The original trial passed interpreter and linked native execution and inspected
generated C. Its source, attempts and logs were retained unchanged in the
review packet. Integration changes only its namespace and IO driver; the
mathematical cases are included in the normal module and audit, and both
outputs are replayed by the retained harness.

The author first tried direct simplification, added `Erased.out_mk`, then exposed
a smaller explicit projection equation. Those attempts failed at the same
proof simplification step. Enabling the two backward transparency options
already used by the frozen compiler made that proof pass, without changing the
expected result or source term. This is concrete proof-authoring friction, not
a demonstrated missing mathematical interface. Typed variable indices and
nested environment tuples also remain author obligations. One successful
caller does not establish a general productivity or performance advantage.

## Checked clients and separating controls

The tagged natural representation forgets a Boolean. `returned` compiles the
existing `lambdaExample`, captures `(n, tag)`, then applies the resulting
function to a later tagged argument. `returned_correct` uses the generic
application theorem. `twice` returns a higher-order function which accepts a
represented function and returns another function; `twice_correct` quantifies
over any represented input function. `runComposed` composes separately returned
functions. Existing `capturedCase` and `letExample` exercise case capture and
let. The direct library caller uses the same primitive and currying API.

`chosenBase` supplies a choice-defined decoder; `runChosenDecoder` still
executes. The choice-defined primitive semantics have independently proved
equalities to the intended arithmetic. Their compiler rejection when retained
as runtime data demonstrates Lean relevance, not a Turing-noncomputability
result about addition.

`same_execution_distinct_semantics` uses a decoder from `Unit` to `Bool` whose
image contains only `false`. Two compatible functions execute identically but
have different semantic results at `true`, so the complete objects differ.
`incompatible_identity` reuses `Squares.no_boolean_identity_square`: arbitrary
runtime functions need not admit a compatible semantic interpretation at all.
`semanticEvidence` separately supplies an executable observation of the semantic
function; it never calls `Erased.out` at runtime.

The vertical client connects the choice-defined semantic addition function to a
lower doubling comparison. `lower_matches` proves the middle-edge agreement;
`verticallyCompared_correct` proves the doubled result using the shared vertical
contract. The semantic edge can change roles mathematically without becoming
executable evidence automatically.

## Reproducible validation

From the repository root in the development environment:

```sh
direnv exec . experiments/executable-higher-order/check.sh
```

An optional argument selects a new artifact directory. The harness freshly
compiles the dependency-free foundation and all new modules into private outputs,
checks four exact negative diagnostics, audits every safe declaration originating
in those modules, emits and links C with `leanc -O2`, and compares interpreter and
native output. Only `propext`, `Classical.choice`, and `Quot.sound` are permitted.
The integrated library also requires the normal full build and exhaustive audit.

The retained native output is:

```text
captured=(12, true) twice=19 composed=15 left=10 right=21 let=98 decoder=12 evidence=true direct=(12, true) vertical=(12, true) independent-a=28 independent-b=46
```

The four controls reject executing the original target with noncomputable
`meaning`, recovering a whole function through `Function.recover`, directly
executing `Erased.out`, and retaining a noncomputable semantic function inside
the original `FunctionRep`. The last isolates the nested semantic-data problem;
the first additionally covers the original target's outer semantic data.

Generated C inspection retains the bodies for closure return, application,
higher-order iteration, composition and the noncomputable-decoder client.
`returned` passes the tagged captured environment to the compiled function;
`runCaptured` projects and invokes the returned implementation. `runTwice`
projects implementations at both nested function levels. `runComposed` invokes
the two retained implementations in order. No choice, semantic-function or
`Erased.out` call occurs in the checked generated realization/caller modules.
This inspection and matching execution are evidence for these clients under the
pinned Lean compiler, not a general compiler correctness or allocation theorem.

Adopt this route for the named full-source closure consumers with supplied
primitive realizations. Retain the enriched mathematical exponential and
logical-relation alternatives. Recursive full-carrier comparison is available
through #796, and [#797's explicit closure-code target](closure-code.md) serves
inspectable code/environment consumers. Broader migration and operational cost
analysis remain separate consumer-driven work. [#235](https://github.com/VladimirMarko/conaled/issues/235)
owns continuing library assessment; [#36](https://github.com/VladimirMarko/conaled/issues/36)
and [#481](https://github.com/VladimirMarko/conaled/issues/481) own the language
and capability contracts. The [setting-relative research report](setting-relative-computability.md)
defines further trials, including dependent and role-relative observations.
The [language requirement](../language-direction.md#computation-follows-the-observation-and-setting)
asks for ordinary projection and composition without recurring extraction
ceremony. This successful library route is evidence toward that goal, not a
reason to narrow it to the present simply typed representation.

[#809](https://github.com/VladimirMarko/conaled/issues/809) owns the saved typed
closure consumer of #797. The completed #792/#793 results extend semantic and
author-interface evidence. [#794's accepted trial](realization-author-trials.md)
supports the eligible nested-closure preference above; [#795's targeted cost
report](../../experiments/realization-costs/Decision.md) records setup/application
and maintenance evidence, with publication acceptance recorded in its tracker.
These results supply no general speed claim and
do not reopen the completed simply typed Lean-closure realization.
