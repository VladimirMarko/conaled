# Selected stack code with measured execution

The [measured realization API](../../Applications/Stack/MeasuredRealization.lean)
connects `compileCode` to the existing measured interpreter. A caller supplies
primitive execution separately and proves its agreement with mathematical
meaning once. `compileCode_measured_correct_of` then gives the source value,
the unchanged arbitrary stack tail, and the exact instruction count together.
The compiler and measured interpreter are unchanged.

## Checked client and cost contract

The [client](../../Examples/MeasuredStackRealization.lean) reuses
`StackMachine.HeldOut.source` from the
[original realization trial](../../Examples/StackRealization.lean). It binds
`(n+4,n)` and returns `(3*(n+4),n)` through both projections. No second source
term or compiler is introduced. Its mathematical primitive interpretation uses
`Classical.choose`; `primitive_correct` connects the supplied executable shift
and triple operations to that meaning.

The source executes 29 instructions: two primitive calls and 27 structural
instructions. Appending first projection followed by shift returns
`3*(n+4)+4` in 31 instructions. `runMeasured_append` connects the composed
execution to the component executions. The optional complete-model proof uses
`Certified.Budget.comp` and `Certified.Budget.primitive`; `complete_code`
connects that model to the selected code and `composed_budget` transfers the
bound to its execution. Count independence from mathematical meaning follows
through `compile_code_independent`, via `compileCode_instructions`.

All generic contracts quantify over the tail type and its value. Retained
specializations include the empty tail and a nested nonempty tail containing
`((17,23),(91,()))`. Input 6 gives `(30,6)` and the continuation gives 34;
input 0 gives `(12,0)` and 16. The nested tail survives unchanged.

Each instruction, including a primitive call, costs one unit. Addition,
multiplication, arbitrary-precision arithmetic, allocation, stack storage,
code construction and compilation are not separately charged. The exact
instruction count is therefore neither a machine-time nor a bit-complexity
bound. `padding_separates` reuses the existing padding counterexample: the same
output and tail have cost 33 instead of 29 after four structural instructions.
Equality of semantic functions does not determine this count, allocation or
runtime. Equality of the selected typed programs does determine their count
under this fixed tariff.

## Direct and complete-model caller obligations

| Route | Setup | Repeated use |
|---|---|---|
| Direct `compileCode` | A typed source; for execution, a primitive interpreter; for mathematical correctness, its pointwise agreement proof | Apply the combined contract to source, environment and arbitrary tail. Establish the desired static count or bound once per code recipe. |
| `compileRealization` | The same inputs plus the existing complete-model package, retaining the mathematical compiler result in `Erased` | `measured_correct_of` exposes the recovered specification in the proposition. `cost_le` reuses an existing model budget. Recovering source semantics uses the existing recovery theorem; recovery is not executed. |

The executable `adapted` client uses the same selected code as `nested` and
retains the same noncomputable mathematical model. The complete-model
composition introduces a named logical model and a code-equality connection;
it buys access to existing `Certified` budget composition, without replacing
the direct route. Cost transfer needs no semantic agreement because this tariff
counts instructions independently of primitive implementation. Value transfer
still requires agreement.

This is a checked comparison by one implementer, not a controlled author-speed
trial. The library preparation consists of the combined contract, instruction
count composition and the adapters exercised here. An initial direct reduction
of the source count exceeded the default 200,000-heartbeat limit; rewriting
through `Program.instructions_append` checks the count at the default limit.
Named bounds also keep budget composition from inferring numeric splits through
large compiled terms. These elaboration observations do not measure runtime.

Adopt the direct contract for selected stack clients that need source semantics
and instruction accounting. Retain the complete-model route when callers
already have model budgets or need recovery. Existing measured APIs and their
hypotheses remain available. This case supports neither a blanket migration nor
a general preference between erased and indexed carriers. Broader author and
migration comparisons remain with [#794](https://github.com/VladimirMarko/conaled/issues/794)
and [#795](https://github.com/VladimirMarko/conaled/issues/795).

## Reproduction and execution boundary

From the repository root, in the pinned environment:

```sh
direnv exec . lake build Examples.MeasuredStackRealization
direnv exec . python3 scripts/test-measured-stack-realization.py /tmp/measured-stack-evidence
```

The artifact directory must not exist. The
[harness](../../scripts/test-measured-stack-realization.py) runs five clients
on inputs 0 and 6 through both Lean's interpreter and a native executable built
from generated C. It checks the independently specified values, tails and
counts. It also requires compilation to reject the same measured execution
when the demanded interpreter is `HeldOut.meaning`. The positive counterpart
uses `HeldOut.execute` and the checked `primitive_correct` realization proof.
The noncomputable meaning remains irrelevant to code construction and native
execution, but is retained by the logical correctness theorem and adapter.

The harness retains generated C, copied dependency C hashes, executable hashes,
compiler version, source hashes, output logs and per-command elapsed times.
It checks that the selected client C contains the five runners and measured
execution, with no reference to `Erased.out`, `Classical.choose` or the
noncomputable meaning. C sources are compiled in the private artifact directory.
The timings are process observations for reproduction, not comparative runtime
benchmarks. Actual interpreter/native agreement tests the chosen inputs; the
arbitrary-input and arbitrary-tail conclusions come from the Lean proofs.

The integrated library build and exhaustive axiom audit remain required for
acceptance. Native compiler and host execution are external realization
assumptions; this work adds no extraction axiom or backend correctness theorem.
