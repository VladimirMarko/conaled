# conaled

conaled is a Lean library built on two ideas from Conal Elliott’s work.
**Compositional correctness** lets us build a program and its proof from
the same parts. **Categorical compilation** lets us interpret one program
in many ways. Both depend on shared interfaces that carry operations and
their laws throughout the library.

## Compositional correctness and categorical compilation

**Compositional correctness is a requirement for contributions to conaled.**
When adding or changing a component, state what it should do, identify the
shared interface it uses or extends, and prove how its behavior meets that
contract. Show how the guarantee composes with the guarantees of its callers
or dependencies. Reuse existing proofs wherever their assumptions fit.

For example, a [commuting square](Squares.lean) relates an implementation
to a mathematical specification. Running the implementation and decoding
the result must agree with decoding the input and applying the specification.
When two squares share the intermediate representation and its meaning,
we can compose their proofs along with their implementations.

A [categorical compiler](FirstOrder.lean) expresses a program using operations
such as composition, pairing and projection. Each backend supplies those
operations and proves the laws they must satisfy. Proving the laws once lets us establish
correctness for every program in the supported language. The
[square backend](SquareCompiler.lean) makes this connection explicit for
a higher-order language.

The [arithmetic language](Examples/ArithmeticPipeline.lean)
supports automatic differentiation over the reals. Over the rationals, three
backends of the same compiler produce stack instructions, incremental
updates and interval bounds. Combining their proofs tells us that updating
a previous answer agrees with running the stack program again. If the input
intervals contain the updated input, the resulting bounds enclose both answers.

This is why we’re building much of the ecosystem from the ground up.
We build on Lean and Mathlib. To reuse a library, a tool or a piece of
infrastructure in an end-to-end proof, we need to show that its actual
behavior satisfies the laws the next component relies on. When an existing
interface hides essential behavior, we may need to build a component whose
behavior we can prove. Where we still rely on an external assumption, state
it explicitly and keep the resulting guarantee conditional. A missing proof
is an open obligation.

[Install conaled](docs/installation.md) · [Build and audit](#build-and-audit) ·
[Find a reusable construction](docs/constructions.md) · [Explore the language programme](#language-experiments)

## Finding your way

Start with [mapped aggregates](Examples/MappedAggregate.lean) for a small
example with a specification, an implementation and a cost comparison.

1. **Read the specification.** Sum the squares of the input entries, then
   square the sum and add one. For `[1, 2, 3]` the sum is 14 and the report is 197.
2. **Change the input.** Write 5 and then −1 to the middle position in one
   patch. The last write wins. The sum becomes 11 and the report becomes 122.
   `repeated_outputs` checks the example. `squares_workload` proves agreement
   with the specification for any sequence of patches.
3. **Compare costs.** For a 100-entry input and the three sparse updates in
   `sparse_bills`, the example’s cost model charges 556 units for incremental
   repair and 1,429 for recomputation. Both totals include setup and
   emitting the outputs. With no updates, recomputation is cheaper.

Follow the import to [the reusable implementation](Applications/Incremental/MappedAggregate.lean).
For other tasks, the [reusable constructions index](docs/constructions.md)
pairs definitions and laws with their assumptions and checked uses.

## What is in the library

These are selected examples and guides. See [compiler applications](APPLICATIONS.md)
for how the proofs fit together.

| Area | Where to start |
|---|---|
| Compilation | [First-order terms](FirstOrder.lean), [higher-order compilation](Compiler.lean), [relational squares](SquareKit/Relations.lean) and [stack execution](Examples/MeasuredStackRealization.lean) |
| Numerical programs | [Automatic differentiation](Applications/AD/Compiler.lean), [matrix and stack agreement](Examples/MatrixStack.lean), [FFT optimality](Examples/FFTUnitaryOptimality.lean) and [circuit timing](Applications/Timing/) |
| Languages and convolution | [Language derivatives and parsing](Applications/Languages/), [sparse convolution and closure](Examples/GeneralizedConvolution.lean) and [shuffle witnesses](Examples/WitnessConvolution.lean) |
| Algorithms and data structures | [Sorting](Examples/TextbookSorting.lean), [tables across representations](Examples/TotalTables.lean), [persistent queues](Examples/PersistentFIFOClient.lean) and [the four textbook projects](docs/textbooks/README.md) |
| Incremental computation and resources | [Incremental search](Examples/IncrementalSearchCosts.lean), [native and compiled loops](Examples/MeasuredLoop.lean) and [resource composition](Examples/Resources.lean) |
| Theories and models | [Lawvere theories](docs/lawvere-theories.md), [dependent syntax in two sheaf models](Examples/DependentSource.lean) and [preservation contracts](docs/research/preservation-contract-inventory.md) |
| Cubical type theory | [Native univalence](SquareKit/Internal/Cubical/NativeUnivalence.lean), [checked specializations](Examples/CubicalNativeUnivalence.lean) and [executable finite transport](Examples/ExecutableUnivalence.lean) |
| Geometry and descent | [Mathlib manifolds](Examples/MathlibManifoldRealization.lean), [action quotients](Examples/ActionQuotientStack.lean), [orbifold coordinates](Examples/OrbifoldCoordinates.lean) and [Weil probes](Examples/WeilProbes.lean) |
| Algebra and combinatorics | [Tensor products and pullbacks](Examples/TensorPullback.lean), [geometric matroids](Examples/GeometricMatroids.lean) and [Plücker charts](Examples/MatroidCharts.lean) |
| Probability and quantum semantics | [Probability kernels](docs/probability.md), [finite Metropolis–Hastings](Examples/MetropolisHastings.lean) and [measurement with classical feedback](Examples/QuantumSemantics.lean) |
| Reactive and interactive systems | [Functional reactive programming](docs/frp-integration.md), [bounded temporal monitoring](docs/temporal-monitor.md), [progress](docs/progress-contracts.md) and [durability](docs/durability-direction.md) |
| Executable representations | [Choosing a realization](docs/realization-callers.md), [graph emission](Examples/GraphEmission.lean), [WebAssembly artifacts](docs/research/wasm-artifacts.md) and [orthographic rendering](docs/research/orthographic-rendering.md) |

### Language experiments

The [language direction](docs/language-direction.md) asks how authors can
make the mathematical setting a parameter of programs and proofs. The
[language programme](docs/research/language-programme/README.md) tests ideas
through executable experiments. The choice of a common language core remains open.

[Build and change a packet parser](docs/research/packet-programme.md)
to see how caller requirements determine compiled state, which checkpoints
survive a grammar change and how a cheaper decoder can lose a chosen answer.

For an integrated example, see how a [dependent pair](Examples/DependentPairSharedClient.lean)
connects proof compilation and execution on a bounded fragment. For a separate
experiment, [define a document editing language](docs/research/language-programme/edit-language.md)
with two interpretations and a stack implementation. The [splice experiment](docs/research/language-programme/splice.md)
then asks what changes when two edits must see the same incoming document.

## Development environment

From the repository root, use `direnv exec . <command>` or enter `nix develop`.
See [installation](docs/installation.md) for a new checkout and the
[development guide](docs/development.md#development-environment) for toolchain changes.

## Build and audit

Use all rows that apply to the changed inputs. Run commands from the repository
root in the development shell, or prefix them with `direnv exec .`.
For long Lean or Lake commands follow [diagnostic capture](docs/diagnostics.md#capturing-lean-diagnostics).
For `check.sh` and `check-candidate.py` follow [managed logging](docs/diagnostics.md#managed-validation).

| When | Command and scope |
|---|---|
| Editing or reviewing construction routes | Run `./check.sh --quick` for local links and Lean entry point spellings. Before review, check [index maintenance](docs/constructions.md#maintenance-and-review) for affected constructions. |
| Finding routes that may need attention | Use `./check.sh --quick --since HEAD` for uncommitted changes. Substitute the task's base commit for `HEAD` to include commits. Review the diff for applicability and omissions. |
| Changing documentation only | Check the affected content, links and anchors directly. The quick check covers the index and its incoming routes. No Lean rebuild is needed. If documenting verification wrappers, record that compiler, dependency, scheduling, source-policy, integrity and audit inputs are unchanged. |
| Changing tooling | Run `./check.sh --tooling`. Select [additional regressions](docs/regression-suites.md#verification-and-specialized-tests) and check [build modes](docs/development.md#build-modes) for affected verification inputs. |
| Replaying isolated experiments | Check [inputs and reproduction requirements](docs/experiments.md) and use the experiment’s own validation. |
| Iterating on Lean | Build the affected module, for example `lake build Examples.MappedAggregate`. |
| Checking the integrated working tree | Run `./check.sh` for the quick check, source policy, public-entrypoint coverage, incremental compilation and exhaustive proof audit. |

### Accepting a Lean candidate

For integrated Lean acceptance, select the [build mode](docs/development.md#build-modes)
and follow [candidate verification](docs/candidate-verification.md) for the
exact commit and its receipt. Focused tests and working-tree builds cannot
certify a commit. For an existing run, [check status](docs/candidate-verification.md#check-status)
before starting another.

### Applications and audit scope

To run an IO application, follow its own protocol and setup instructions, such
as the [FRP driver](docs/research/frp-driver.md) or
[finite-circuit service](docs/research/indefinite-reactive-service.md).

## Proof and execution boundary

The [proof audit](docs/proof-audit.md) checks transitive axiom dependencies
of integrated kernel-safe declarations, including private and generated proofs.
It allows only `propext`, `Classical.choice` and `Quot.sound`. See
[ProofAudit.lean](ProofAudit.lean) for the implementation.

We still have to check that the specification captures what we intended.
Read each theorem’s assumptions and the observations it preserves. Some
specifications are noncomputable. Cost theorems count operations under explicit
models. Wall-clock measurements depend on the workload and host.

- **Build infrastructure** matters even for our own proofs. A correct audit
  of a compiled module tells us about the requested source revision only if
  the build supplied the right artifact. Our verifier checks revisions and
  artifact integrity. Proving that the [whole verification process](docs/research/verification-architecture-plan.md)
  establishes the claimed result for that revision remains a goal.
- **Univalence** concerns paths and equivalences inside the cubical model.
  Lean’s kernel equality stays unchanged. The [executable adapter](Applications/Representations/ExecutableTransport.lean)
  uses supplied maps and proofs that they implement the required observations.
- **WebAssembly** proofs cover a [transcription of selected rules](docs/research/wasm-standard-subset.md).
  [Binary correspondence](docs/research/wasm-binary.md) leaves engine behavior,
  loading and data exchange with the host as separate assumptions.
- **Reactive execution** uses discrete observations. The [runtime contracts](docs/research/frp-runtime-follow-up.md)
  cover specific drivers. General dynamic switching, asynchronous scheduling
  and crash-recoverable delivery remain outside their guarantees.

## Library layout

For a focused client, import the module that defines the operations you need.
[SquareApplications.lean](SquareApplications.lean) imports the integrated library.

| Location | Contents |
|---|---|
| [Squares](Squares.lean), [Compiler](Compiler.lean) and other root Lean modules | Original foundations and compiler interfaces |
| [SquareKit/](SquareKit/) | Shared mathematical structures, internal languages, interpretations and proofs |
| [Applications/](Applications/) | Domain libraries with implementations and semantic or resource contracts |
| [Examples/](Examples/) | Checked specializations, test cases and theorems connecting libraries |
| [scripts/](scripts/) and [tests/](tests/) | Verification tools, executable drivers, [regression suites](docs/regression-suites.md) and fixtures |
| [experiments/](experiments/) | Isolated investigations with their own inputs and validation |
| [docs/research/](docs/research/) and [docs/adr/](docs/adr/) | Investigations, evidence and architecture decisions |

See the [glossary](GLOSSARY.md) for shared terms, [design guide](DESIGN.md)
for architectural entry points and [sources](docs/SOURCES.md) for references,
including Conal Elliott’s Felix.

## Workstreams and shared components

Use [GitHub Issues](https://github.com/VladimirMarko/conaled/issues) for current
scope, dependencies and status. Start with the relevant effort below. When
coordinating work, link the issue that owns your deliverable’s acceptance criteria.

| Effort | Coordination |
|---|---|
| Language design and compilation | Executable author experiments [#900](https://github.com/VladimirMarko/conaled/issues/900), internal languages [#36](https://github.com/VladimirMarko/conaled/issues/36), recursion [#109](https://github.com/VladimirMarko/conaled/issues/109) and frontend requirements [#481](https://github.com/VladimirMarko/conaled/issues/481) |
| Models and transport | Preservation [#235](https://github.com/VladimirMarko/conaled/issues/235), dependent semantics [#289](https://github.com/VladimirMarko/conaled/issues/289), theory interfaces [#290](https://github.com/VladimirMarko/conaled/issues/290) and representable classification [#647](https://github.com/VladimirMarko/conaled/issues/647) |
| Construction and observation | [Research direction](docs/research/construction-observation-research-assessment.md), theory extensions [#288](https://github.com/VladimirMarko/conaled/issues/288) and logical correspondences [#200](https://github.com/VladimirMarko/conaled/issues/200) |
| Topos theory and algebraic geometry | [Sheaf models and geometric base change #1441](https://github.com/VladimirMarko/conaled/issues/1441) |
| Algebra and geometry | Convolution [#681](https://github.com/VladimirMarko/conaled/issues/681), descent and quotient stacks [#666](https://github.com/VladimirMarko/conaled/issues/666), F₁ geometry [#733](https://github.com/VladimirMarko/conaled/issues/733) and matroids with coefficients [#737](https://github.com/VladimirMarko/conaled/issues/737) |
| Orbifolds and rendering | Orbifold theory [#32](https://github.com/VladimirMarko/conaled/issues/32), simulator [#34](https://github.com/VladimirMarko/conaled/issues/34) and the [rendering direction](docs/rendering-direction.md) |
| Algorithms and textbooks | Algorithm Design with Haskell [#149](https://github.com/VladimirMarko/conaled/issues/149), VFA, FDSA and PFDS integration [#558](https://github.com/VladimirMarko/conaled/issues/558) and data-structure toolkits [#174](https://github.com/VladimirMarko/conaled/issues/174) |
| Reactive systems and interaction | FRP runtime [#27](https://github.com/VladimirMarko/conaled/issues/27), interaction contracts [#196](https://github.com/VladimirMarko/conaled/issues/196) and durability [#225](https://github.com/VladimirMarko/conaled/issues/225) |
| Hardware | [FPGA and hardware architecture directions](docs/extensions.md#hardware-research-and-external-realizations) |
| Verification and tooling | Native tooling [#591](https://github.com/VladimirMarko/conaled/issues/591), audit refinement [#43](https://github.com/VladimirMarko/conaled/issues/43), verified artifact reuse [#222](https://github.com/VladimirMarko/conaled/issues/222) and fast validation [#881](https://github.com/VladimirMarko/conaled/issues/881) |

The [Felix port, issue 8](https://github.com/VladimirMarko/conaled/issues/8) is a
historical record. Follow the active topics above for further work.

Choose module and interface boundaries from actual reuse and dependencies.
A shared component can serve several workstreams. Useful work need not wait
for a new classification or umbrella issue. Update this index when it stops
helping readers find work.

## Parallel and experimental developments

Alternative implementations can coexist when their contracts and purpose are
clear. Integrated experimental code meets the same proof and validation standard
as the rest of the library; label its evolving interface and unresolved questions
in its module or application documentation. Isolated experiments need their own
validation and are outside the main build. See [replaying experiments](docs/experiments.md)
for historical inputs and host assumptions.

Use checked specializations alongside formal claims and review statements
against their intended mathematics. [AGENTS.md](AGENTS.md) gives the repository's
implementation and independent-review workflow. Evaluate changes by mathematical
quality, usability, and maintainability; development history helps explain
constraints and migration choices.

## Historical material

[docs/history/](docs/history/) holds source material useful for recovery and
understanding design choices. For current APIs, start with the code and examples
above. Historical checkpoints are outside the integrated build.
