# Bounded explicit closure code

[#797](https://github.com/VladimirMarko/conaled/issues/797) adds an operational
interpreter for the existing `CategoricalCompiler.Code`. At function types,
`SquareKit.ClosureCode.Value` stores a typed body and its captured environment.
The function value contains no host-language function. The supplied primitive
table remains the explicit boundary to host operations.

The consumer is the [#783 independent caller](../../Examples/ExecutableHigherOrder.lean):
return a function capturing both a scalar `s` and another function
`n ↦ k*n+1`, then apply it to `x`. The checked expectation is `k*(s+x)+1`.
The [examples](../../Examples/ClosureCode.lean) reuse that caller's source term,
prove equality with its result, and execute both implementations.

## Fragment and representation

The fragment is the whole existing simply typed source language: base, unit,
products, sums and recursively nested arrows; variables, lambda, application,
products/projections, sum injection/case, let and supplied primitives. There is
no general recursion. A primitive is admitted only with its supplied executable
operation and the contracts below.

An explicit closure contains:

```text
body : Code Prim (product environmentType argumentType) resultType
environment : Value R Prim environmentType
```

The environment type is existential in the closure constructor. Nested products
retain the source context order, with the newest variable on the right.
Function arguments and results are ordinary `Value` constructors; an environment
can itself contain closures. All captured runtime data, including tags forgotten
by a decoder, stays in the environment. No free-variable pruning, code-address
table, heap or garbage collector is introduced.

`inspectCode` prints the operation tree using caller-supplied primitive names.
`Value.inspect` prints that tree together with every captured value, using a
caller-supplied base-value printer. These are inspection functions, not codecs.
The generic representation is finite as a constructor tree but permits arbitrary
base payloads and primitive vocabularies.

### Existing interfaces inspected

| Existing target | Connection and difference |
| --- | --- |
| `CategoricalCompiler.Code`, `rawTarget`, `run` | Reused unchanged. `compile (rawTarget Prim)` is the existing compiler, and `run` is the independent denotation. There is no second source compiler. |
| [#783 executable function carrier](executable-higher-order.md) | Stores Lean functions with erased full semantics. This target stores code and environments and dispatches applications through its interpreter. |
| [#796 recursive comparison](recursive-carrier-comparison.md) | Reused for comparison to the enriched and executable carriers, with full decoding and selected-runtime conversion kept distinct. |
| `Applications/Stack/Machine.lean` | Explicit first-order accumulator/stack sequences with an arbitrary-tail theorem. Its right-to-left product schedule and stack-effect indices remain unchanged. Closure code evaluates the left component before the right and has explicit branching and closure application. No lowering to stack bytecode is claimed. |
| `HigherOrderComparison` and `WeakHigherOrder` | Their behavioral values contain host functions and latent computations. They establish different cost/observation contracts, rather than inspectable closures. |
| `Internal/GraphTarget` and graph emission | Their code represents the selected proof-graph fragment. Its typing and proof observations do not supply runtime closure storage or invocation. |
| [Wasm artifacts](wasm-artifacts.md) | The existing selected Boolean circuit ABI has no closure/environment protocol. This work does not extend it. |

## Operational and semantic contracts

`execute P fuel code input` returns either a typed value and an execution trace
or `none` for insufficient depth fuel. Composition and pairing are sequential,
left to right. A lambda creates a closure without running its body. Application
reads that closure's body and evaluates it on the pair of its exact captured
environment and new argument. Sum elimination runs only the selected branch.

`Executes` gives typed call-by-value operational derivations independently of
fuel. `execute_derivation` converts every successful interpreter result to a
derivation. `Executes.complete` executes any derivation at every fuel at least
its trace height. Thus fuel exhaustion is a bounded refusal, not an alternative
source result or a divergence assertion.

There are two primitive requirements:

* `Correct P decode meaning` states exact decoding of each primitive result.
  At arrows, it compares the full semantic function on all semantic arguments,
  including arguments outside the runtime decoder image.
* `Total P` states preservation of logical reducibility. At a function type,
  reducibility requires finite operational execution on every reducible
  argument and reducibility of its result. It is a local primitive obligation,
  not an assumed termination theorem for the source program.

The arithmetic and independent-caller primitive packages discharge both
requirements. Their outputs are base values, so totality is immediate.
Higher-order primitive packages must supply their own applicable totality and
correctness evidence. An operation's tariff also comes from the supplier.
These logical requirements do not make a noncomputable supplied implementation
executable; actual native/interpreter tests remain separate.

`code_total` proves termination and reducibility preservation by induction over
the existing code. `value_reducible` then proves that every finite explicit value,
including closures with captured functions, is reducible. Consequently
`compile_simulation` quantifies over **every source term, context and explicit
environment**, without assuming termination of that term or limiting inputs to
closed/first-order values. It produces a value, a trace, execution at every
sufficient fuel, and full decoded equality with the existing source `eval`.
It composes operational soundness with `compile_sound rawTarget rawSound`.
`compile_correct` also covers any supplied successful fuel execution without
needing the primitive totality premise.

Decoding a closure uses `run meaning body` on the decoded captured environment.
That is a mathematical function, not a runtime extraction operation.
Noncomputable meanings and decoders therefore remain admissible. The retained
arithmetic execution uses #783's choice-defined meaning, and the checked
specialization also uses its choice-defined decoder.

## Comparison and missing semantic information

`compare_old` composes explicit-code correctness with #796's `compile_forward`
and `decode_forward`. Its conclusion is equality of complete decoded values
against the old target transported to the executable carrier. A checked
specialization compares a returned captured function, not just one application.
It uses the original primitive package and its existing exact `PrimitiveBridge`.

The observations remain distinct:

* Full decoded equality retains the entire semantic function.
* #796's selected-runtime equivalence preserves runtime tags and selected
  functions between its two carriers. This target does not claim that arbitrary
  Lean functions can be converted to explicit finite code, or that its closure
  data equals a Lean function carrier.
* Application-only `Related` may forget off-image semantics. It cannot justify
  an arbitrary semantic-inspection primitive.

`Obstruction.no_runtime_encoding_inspector` factors an arbitrary representation
through an old function's runtime edge and reuses #796's
`OffImage.no_runtime_only_inspector`. Even encoding that edge as explicit closure
data cannot recover the absent selected semantic witness. Its specialization
uses this target's `Value`. The old inspector's observation is unchanged:
reading the semantic function at 1 must preserve its selected runtime result.
The weaker decoder-only replacement rejected in #796 is not substituted.

An unsupported semantic-only request therefore needs additional executable
information or must be rejected. The native harness checks compiler rejection
of executing the noncomputable semantic decoder and of reading `Erased.out`.
The library neither invents a primitive implementation nor infers a full
conversion from the weaker application relation.

## Declared accounting model

Every visited code constructor contributes one dispatch step. Trace events
separately identify:

* closure creation;
* closure application, in addition to all body work;
* captured environment tree cells;
* primitive calls and their supplied tariffs.

`Value.cells` counts each base payload, unit, product node, sum node and closure
node as one cell and recursively counts its captured values. It excludes body
code storage and the size of an arbitrary base payload. `Trace.stored` sums this
cell count at each creation, a cumulative tree-copy model. It is neither peak
live memory nor a claim about Lean's sharing, reference counts or allocation.
Primitive-internal work/allocation belongs to its tariff, not to these structural
events. Source construction and rendering are outside interpreter trace costs.

The proved bounds are:

```text
creations + applications + primitiveCalls ≤ steps
stored ≤ creations * maximum captured cells in the trace
steps + 1 ≤ 2 ^ trace.height
successful execute at fuel n ⇒ trace.height ≤ n ⇒ steps + 1 ≤ 2 ^ n
```

The fuel bound is deliberately coarse. The maximum captured size is measured
from the execution trace, not inferred from source size. Higher-order duplication
and primitive tariffs rule out treating a source-node count as a general runtime
bound. Semantic equality alone supplies no equality of resource observations.

For the caller, creation retains six modeled environment cells: the outer pair,
the context pair, unit, the captured function node, its captured base value, and
the scalar. A checked constructor equation preserves that entire environment.
The captured affine function uses a finite repeated-addition code tree selected
by `k`; this is a supplied code representation of the independent caller's
function, not an automatic translation of arbitrary Lean functions.
Its repeated additions retain the captured `true` tag, whereas the independent
caller's supplied affine function negates its argument tag. Their mathematical
functions agree, but their selected output tags need not. The comparison theorem
therefore states full decoded equality, not selected-runtime equality for these
two supplied affine implementations. Both targets preserve their own captured
values exactly. The arithmetic primitive package separately reuses #783's
selected arithmetic tag operations.

## Validation and adoption

Library preparation consists of the explicit value type, interpreter, operational
derivations, reducibility proof, comparison and accounting laws. A client supplies
its primitive operations/tariffs and local correctness/totality proofs, then
uses the existing source term. The retained caller additionally supplies explicit
code for its captured affine function. It does not supply a new per-term compiler
or extraction proof. This is implementation-author evidence, not a fresh held-out
author trial. Author time and token cost were not measured; native dependency
compilation below is setup cost, not recurring caller authoring time.

Run in the pinned development environment:

```sh
direnv exec . experiments/closure-code/check.sh
```

An optional argument selects a new artifact directory. The harness builds the
focused modules, checks exact negative compiler diagnostics, audits every safe
declaration from the two new modules, emits C and links the actual generated-C
dependency closure with `leanc -O2`. Dependency C is read-only; temporary objects
and the native executable stay in the artifact directory.

It compares native and interpreter output for `(k,s,x)=(3,4,5)` and `(5,2,7)`:
28 and 46, equal to #783's independent caller. Actual wrong-order execution gives
20 and 38; swapping the two nested scalar captures gives 22 and 42. Further
executions check nested application (19), lexical shadowing (12 rather than 14),
both captured sum branches (10 and 21), let (98), and zero-fuel refusal. Printed
closures expose the captured scalar, function environment and body code.
Generated-C inspection retains constructor-dispatch and inspection bodies and
rejects calls to erased recovery or choice-defined semantics in the new modules.

The harness records source/dependency hashes, compiler version, native build
elapsed time and three runtime measurements of a 10,000-invocation workload with
a consumed checksum. Modeled counts and measured runtime are separate outputs.
The build time includes native dependency compilation. Runtime measurements
cover the declared loop, including code/environment construction and trace
production; they do not measure interpreter dispatch alone. This is evidence
under the pinned Lean compiler and host, not a compiler-correctness theorem,
hardware-cost claim or universal complexity comparison.

The 2026-12-08 focused run audited 478 safe declarations, including private
declarations, and linked 664 generated-C inputs in 622.670 seconds. Native and
interpreter output matched. Creation used one dispatch, one closure and six
modeled captured cells in both cases. Applications used 29/37 dispatches,
two closure applications, and 4/6 primitive calls at unit tariff, with trace
depths 10/14 respectively.

Three 10,000-invocation native samples took 29.925428, 28.973836 and 25.773600 ms,
each with checksum 1,615,000. Other workers were compiling concurrently; these
are exploratory measurements, not a quiet-window comparison. Recorded Linux
boottime/monotonic differences exclude a suspension spanning these samples.
The initial harness stopped after successful linking because its artifact
extractor selected generated wrapper functions. The corrected post-link stage
retained `___redArg` bodies, verified unchanged compiled-source and C-input
hashes, and passed against that same native executable. No second native
dependency build was needed. Independent review, integrated audit and any
quiet-window repeats remain separate acceptance activities.

Adopt this target for bounded consumers that need to inspect captured code and
environments and can supply primitive operations. Retain the existing Lean
closure target for ordinary native function consumers and the stack target for
its first-order stack contract. No blanket migration is justified.

### Persisted-caller continuation

Serialization is explicitly excluded. For a consumer that saves the returned
affine closure and invokes it after process restart, a continuation must:

1. choose a finite primitive vocabulary/version and concrete base-value format;
2. encode types, code, nested environments and shared-code identities as finite bytes;
3. implement a rejecting typed decoder and prove encode/decode recovery;
4. prove decoded closure invocation preserves the selected result and witnesses;
5. execute save/reload/invoke and malformed/version-mismatch rejection in a
   specified external artifact host.

The inspection string supplies none of those contracts. Root should reconcile
this consumer-specific continuation under #797 with preservation owner #235,
language owner #36 and admission owner #481. No Wasm ABI extension or arbitrary
Lean-function serialization is presumed.
