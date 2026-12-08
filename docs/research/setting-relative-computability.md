# Computability relative to observations and settings

The language should compile an ordinary projection of a computable first value
even when its pair contains a noncomputable second value, without requiring
the caller to introduce an erased wrapper, select a staging combinator, or prove
an extraction equation at each use. Composition, higher-order values and
dependent data remain part of this requirement. The completed
[#781](https://github.com/VladimirMarko/conaled/issues/781),
[#782](https://github.com/VladimirMarko/conaled/issues/782) and
[#783](https://github.com/VladimirMarko/conaled/issues/783) experiments establish
useful Lean realizations, but their explicit representation and staging work
does not settle this language requirement. See the retained
[square](executable-realization.md), [stack](stack-realization.md) and
[higher-order](executable-higher-order.md) evidence.

The completed [#793 frontend](observation-frontend.md) now supplies an opt-in
route for its supported pure-total observation fragment. The
[approved caller guide](../realization-callers.md) records #794's accepted
author/capability choices separately from [#795's targeted cost
findings](../../experiments/realization-costs/Decision.md), whose publication
acceptance is recorded in its tracker. The source comparison and original trial plan below retain their
historical scope.

This report distinguishes source-backed findings from proposed trials. It
inspects Felix at the exact [SOURCES pin](../SOURCES.md),
`6f36d28097db7ea5f5df3263db3e8be08f74e490`, Lean's installed official
`v4.35.0` sources, and the versioned Agda `2.8.0` documentation and compiler
source linked below. The Agda reference release is not a claim about the
compiler originally used to validate Felix. Sources were inspected on
2026-12-03. The standalone Lean projection probes below were executed with the
pinned compiler. No Agda/backend probe or integrated Lean build was run for this
report; the existing reports retain their own validation scopes.

## What the pair example requires

For a transparent mathematical construction `(a, b)`, the equation
`fst (a, b) = a` gives an immediate extraction route when `a` has an executable
realization and `b` is irrelevant to the selected observation. The language
should discover and use that route through ordinary definitions and composition
in its supported fragment. An opaque constant `p : A × B` supplies neither
an implementation of `fst p` nor an equation identifying it with known
executable data. A separately compiled producer can instead expose a reusable
observation-specific implementation and correctness contract. That contract
belongs at the abstraction boundary, rather than being reconstructed by every
caller.

These statements concern pure total product semantics. In an operational
setting with divergence, exceptions or effects, evaluating the discarded
expression can itself be observable. For example, strict evaluation of
`fst (a, loop)` diverges while a lazy projection can return `a`. Erasure must
preserve the selected termination/effect observations or establish that the
discarded computation cannot affect them. An undefined postulate, a diverging
program and a total mathematical function without an algorithm are different
negative controls. Treating all three as an unneeded second field would hide
the semantic question.

Kernel reduction, executable extraction and mathematical equality are also
different evidence. Lean documents that propositional casts can block kernel
normalization while compilation erases the proofs and computes a result;
choice used to manufacture demanded data has no corresponding general
algorithm. Thus neither successful kernel reduction nor successful compiled
execution can be inferred solely from the other.
[Lean: Axioms and Computation](https://lean-lang.org/theorem_proving_in_lean4/Axioms-and-Computation/)

## Executed Lean projection baseline

Save this probe as `/tmp/pair-projection.lean` and run
`direnv exec . lean /tmp/pair-projection.lean` from the repository root:

```lean
import Lean
noncomputable def chosen : Nat := Classical.choice (show Nonempty Nat from ⟨7⟩)
def direct : Nat := (3, chosen).1
#eval direct
noncomputable def boxed : Nat × Nat := (3, chosen)
def throughBox : Nat := boxed.1
#eval throughBox
def first (p : Nat × Nat) : Nat := p.1
def throughCall : Nat := first (3, chosen)
#eval throughCall
```

Lean 4.35.0 rejects all three executable definitions with
`lean.dependsOnNoncomputable`: `direct` and `throughCall` depend on `chosen`,
while `throughBox` depends on `boxed`. Their `#eval` commands also fail. The
command exits with status 1; these are expected negative results, independently
replayed during this assessment. The projection equation alone therefore does
not make this pinned host compiler produce executable code, even for the direct
transparent pair. This test establishes a compiler boundary, not mathematical
noncomputability of `chosen` or of the selected constant value. It uses no
project modules and makes no integrated-library or Agda execution claim.
The companion kernel probe succeeds as a separate file:

```lean
import Lean
noncomputable def chosen : Nat := Classical.choice (show Nonempty Nat from ⟨7⟩)
example : (3, chosen).1 = (3 : Nat) := rfl
#reduce (3, chosen).1
```

Running the same command on that file exits with status 0 and prints `3`.
Thus kernel projection reduces and its equation is proved by `rfl`, while the
ordinary compiled definitions above fail. This is a measured distinction
between the two mechanisms on these exact inputs, not a general impossibility
result for a different encoding or compiler. Both probes were independently
replayed; their [issue record](https://github.com/VladimirMarko/conaled/issues/793#issuecomment-7390182182)
also preserves the originating assessment.

[#793](https://github.com/VladimirMarko/conaled/issues/793) owns the positive
ordinary-syntax prototype and the matched Felix/Agda backend comparisons in the
trial table below.

## Lean, Agda and the pinned Felix construction

| Question | Evidence and consequence |
|---|---|
| Does Lean `noncomputable` prove mathematical noncomputability? | No. The modifier exempts a definition from compilation. A definition can denote a computable function while using a presentation that the compiler cannot execute. An equality with an executable implementation can justify replacement. [Modifiers](https://lean-lang.org/doc/reference/latest/Definitions/Modifiers/), pinned [`CSimpAttr.lean`](https://github.com/leanprover/lean4/blob/v4.35.0/src/Lean/Compiler/CSimpAttr.lean). |
| What does Lean retain through erasure? | `Erased.mk` hides a value in a predicate and existence proof; `out` uses choice. The round-trip theorems retain full logical identity, while runtime erasure cannot reconstruct the hidden value. [`Erased.lean`](https://github.com/leanprover/lean4/blob/v4.35.0/src/Init/Data/Erased.lean). |
| Why can indexed construction pass while ordinary composition fails? | Lean's `visitCtor` allows noncomputable constructor parameters that a later pass erases. Ordinary argument processing does not provide that blanket exemption. The retained experiments test this boundary; an indexed type alone is no execution guarantee. [`ToLCNF.lean`](https://github.com/leanprover/lean4/blob/v4.35.0/src/Lean/Compiler/LCNF/ToLCNF.lean). |
| Does Agda provide a direct counterpart to the whole `noncomputable` workflow? | Its mechanisms serve different purposes: postulates introduce assumptions without definitions, module parameters expose assumptions, and erasure controls runtime relevance. None of these by itself supplies an algorithm for an arbitrary assumed value. [Postulates](https://agda.readthedocs.io/en/v2.8.0/language/postulates.html). |

Agda's `@0`/`@erased`, with `--erasure`, is a checked runtime relevance
discipline. It supports function arguments, higher-order arguments, definitions
and record fields. Erased values can matter during type checking, but runtime
code cannot use them as data. An erased field's projection is itself erased.
The rules constrain dependent elimination; in the documented release,
`--without-K` further restricts erased matching. Higher-order erased arguments
may become placeholders rather than disappear from the calling convention.
These are useful language capabilities to compare with Lean's encodings, not
evidence that Agda automatically extracts every computable observation.
[Run-time Irrelevance](https://agda.readthedocs.io/en/v2.8.0/language/runtime-irrelevance.html)

Dot irrelevance is stronger: irrelevant arguments are ignored in definitional
equality as well as erased, and cannot be used in relevant positions. Replacing
a semantically significant field with a dotted field can therefore change the
mathematical interface. It is not an interchangeable spelling of `@0` or of
Lean's logically recoverable `Erased`.
[Irrelevance](https://agda.readthedocs.io/en/v2.8.0/language/irrelevance.html)

Agda's GHC backend offers default lazy compilation, `--ghc-strict-data` and
`--ghc-strict`; the strict modes have documented exceptions. Compiler-inferred
erasure also has limits for calls through variables and result types whose
erasability depends on arguments. Consequently, a lazy run that avoids an
unused field does not establish a type-directed, backend-independent guarantee.
The backend source selects lazy/eager treeless translation and compiles ordinary
unimplemented axioms to an error when evaluated. Those errors do not implement
the postulates.
[Compilers](https://agda.readthedocs.io/en/v2.8.0/tools/compilers.html),
[MAlonzo `Compiler.hs`](https://github.com/agda/agda/blob/v2.8.0/src/full/Agda/Compiler/MAlonzo/Compiler.hs)

An Agda `COMPILE` pragma can give a postulate a foreign implementation, but the
postulate remains uninterpreted during type checking. Giving a defined function
a foreign implementation does not check behavioral equivalence. `--safe`
rejects ordinary postulates, termination overrides and `COMPILE` pragmas,
among other features, and requires safe imports. A trusted executable primitive
therefore needs a stated implementation contract and trust boundary; writing
an axiom or supplying an unchecked foreign body is insufficient.
[Foreign Function Interface](https://agda.readthedocs.io/en/v2.8.0/language/foreign-function-interface.html),
[Safe Agda](https://agda.readthedocs.io/en/v2.8.0/language/safe-agda.html)

At the Felix pin, [`Comma.Type`](https://github.com/conal/felix/blob/6f36d28097db7ea5f5df3263db3e8be08f74e490/src/Felix/Construct/Comma/Type.agda)
declares ordinary fields `f₁`, `f₂` and `↻`, with `--safe --without-K`.
None is dotted or marked `@0`. Its forgetful homomorphisms project the first,
second or both arrows. [`Comma.Raw`](https://github.com/conal/felix/blob/6f36d28097db7ea5f5df3263db3e8be08f74e490/src/Felix/Construct/Comma/Raw.agda)
constructs both composites and their commuting proof.
[`Comma.Vertical`](https://github.com/conal/felix/blob/6f36d28097db7ea5f5df3263db3e8be08f74e490/src/Felix/Construct/Comma/Vertical.agda)
retains the outside arrows while using the middle-arrow agreement in its proof.
This supplies exact mathematical dependency evidence. It does not supply a
global erased-field policy or a checked backend extraction theorem. Both
edges have legitimate roles, so permanently erasing one edge would narrow the
interface.

Felix's broader architectural contribution remains relevant:
[`Homomorphism`](https://github.com/conal/felix/blob/6f36d28097db7ea5f5df3263db3e8be08f74e490/src/Felix/Homomorphism.agda)
separates maps from preservation laws,
[`MakeLawful`](https://github.com/conal/felix/blob/6f36d28097db7ea5f5df3263db3e8be08f74e490/src/Felix/MakeLawful.agda)
transports laws through the chosen equivalence, and
[`Prop`](https://github.com/conal/felix/blob/6f36d28097db7ea5f5df3263db3e8be08f74e490/src/Felix/Prop.agda)
packages closure of morphism properties under operations. These are useful
starting points for compositional executable obligations. The predicate name
does not itself provide code or a termination theorem.

There is no justified overall expressivity ranking here. Mathematical
expressivity concerns which constructions, equalities and assumptions can be
stated and justified. Constructive execution concerns which observations have
algorithms under specified capabilities. Automation concerns how much of that
evidence the tool discovers. Classical reasoning, a richer relevance discipline
and a convenient backend can improve different axes. A migration must preserve
the required mathematics and its assumptions, then demonstrate execution and
author effort separately.

## A compositional, setting-relative requirement

The proposed language judgment should name a mathematical setting, a
computational model and available capabilities, an input representation, and
the requested observation. Its evidence should connect an executable artifact
to that observation of the mathematical construction. A preservation theorem
alone is insufficient if no artifact or evaluator is supplied. Termination,
progress and resource bounds are separate obligations, with totality and
correct lowering guaranteed for the fragment that claims them.

For a pure total construction `f : A → B` and observation `o : B → O`, the
target is an implementation of `o ∘ f`, not necessarily a runtime
representation of every part of `B`. The general contract can use relations,
witnesses or approximations where ordinary equality is inappropriate. A
different observation may demand data that the first implementation erased.
Logical full-model recovery must remain distinct from runtime recovery.

Composition must track what the consumer needs from the producer. Merely
combining declarations labelled executable is insufficient when their
representations, observations or capability assumptions differ. Shared
constructors should derive the combined executable obligation, preserve its
semantic contract, and report any missing primitive, relevance law or
termination evidence at the boundary. The same field can be runtime data for
one observation, an index for another, and proof-only for a third.

Higher-order evidence must cover application to supported arguments and
captured environments, not just production of a function-shaped value. A
closure whose observable result demands a hidden semantic function needs an
implementation of that function. Dependent evidence must distinguish indices
used only in types from values needed for runtime branches, transport,
decoding or representation selection. Substitution and composition must
preserve that distinction. These requirements extend the existing higher-order
result; they are not discharged by its non-dependent function carrier.

As a proposed separating example, compare an ordinary computable setting with
one that supplies an oracle for the characteristic function of the halting
problem. The same syntax can be executable relative to the oracle capability
while lacking a realization into the ordinary model. A finite artifact naming
the oracle does not implement it. Changing computational capabilities does
not automatically change the setting's logical rules, and transport between
settings needs evidence for the principles and observations actually used.

Useful automation can combine demand propagation, partial evaluation,
proof-directed replacement and inference of reusable relevance/capability
requirements. Explicit contracts remain available at abstraction boundaries;
ordinary supported projection and composition should not expose this machinery
as recurring author work. Diagnostics should distinguish a proved obstruction,
a missing capability, an unsupported fragment and failure to find evidence.
An inference failure is not a theorem of noncomputability.

There can be no complete terminating analyzer for arbitrary program behavior
in a setting containing general machine computation. Turing's undecidability
argument already rules out a general finite decision procedure for the machine
property studied there. Restricting a supported fragment, accepting supplied
proofs, and extending capabilities give useful guarantees without claiming
such a decision procedure. These limits constrain complete automation, not
the requirement to eliminate avoidable caller ceremony or to study stronger
settings.
[Turing, *On Computable Numbers*, §8](https://www.cs.virginia.edu/~robins/Turing_Paper_1936.pdf)

## Reuse of construction and observation contracts

The executable objective continues the existing
[construction/observation direction](../language-direction.md#construction-observation-and-verified-presentations).
[#267's observation-extension contracts](observation-extension-contracts.md)
prove compatibility, restriction and quotient descent, including a parser
counterexample: equal Boolean recognition does not determine the selected
parse witness. Its `selected_no_factor` rules out even a noncomputable function
recovering that exact observation from the old quotient. A stronger execution
setting alone cannot restore information the representation forgot.
[#268's local compatibility laws](compositional-constructor-observer-laws.md)
yield semantics for arbitrary finite composites in their supported rule format.
[#269's transport assessment](pairing-observation-transport.md) recommends
forward representation and backward query transport with explicit comparisons;
it remains research, not a checked general transport adapter.

Reuse these contracts where their hypotheses apply. They do not establish
executable realizations, totality or lowering for the new observation fragment.
Changing observers may require a refined representation and new realization
evidence; logical full-model recovery is not recovery from erased runtime data.
The existing successor map makes that boundary testable; the
[durable handoff](https://github.com/VladimirMarko/conaled/issues/235#issuecomment-7390874893)
records the combined scope and coordination:

- [#792](https://github.com/VladimirMarko/conaled/issues/792) owns the
  setting-relative contract, connecting observation compatibility and transport
  to separately supplied computational capabilities and realization evidence.
- [#793](https://github.com/VladimirMarko/conaled/issues/793) owns a changed-observer
  test: preserve ordinary execution for the weaker observation, diagnose the
  stronger observer's missing information, and test a repair with an adequate
  representation and executable evidence.
- [#794](https://github.com/VladimirMarko/conaled/issues/794) owns the parser-witness
  compatibility and independent-author trial, retaining the exact selected
  witness and the Boolean-recognition control under their distinct contracts.

## Trials required before a wider migration

The table retains the original proposed experiments, rather than asserting that
every cell passed. Completed evidence is in the
[#793 frontend report](observation-frontend.md) and
[#794 author report](realization-author-trials.md), with their failures and
limitations. For further comparisons, freeze each
interface, mathematical contract, source/toolchain revisions and allowed
assistance before comparing held-out callers. Retain rejected cases and
generated artifacts as well as successful output.

| Trial | Required positive and separating cases | Acceptance evidence |
|---|---|---|
| Ordinary projection and abstraction | Transparent pair with executable first value and irrelevant noncomputable second; nested composition; named definitions; separately compiled producer with an observation contract; opaque arbitrary pair without such evidence. | Supported ordinary syntax runs without per-use wrappers or extraction proofs. Opaque failure identifies the missing contract. Retain kernel reduction and compiled results separately. |
| Felix square roles and backends | Instantiate the pinned comma construction with concrete executable operations. Request each edge in different clients, then horizontal and vertical composition. Compare ordinary fields, `@0` and dot variants under preserved mathematical contracts. | Run default GHC, strict-data GHC, strict GHC and JavaScript with pinned versions/options. Inspect emitted code and distinguish explicit erasure from unused thunks and optimization. Any reduced observation/equality contract is reported as a different trial. |
| Higher-order and dependent clients | Reuse #783's captured environment, lambda, application and nested pair; add a function whose result demands hidden data. Add a dependent package with a type-only index and one whose branch/decoder demands the index. | Preserve full logical recovery and original compiler theorems; execute positive observations; reject demanded unavailable data. Do not claim general dependent extraction from first-order success. |
| Relative capabilities and totality | Run one source in ordinary and oracle-relative settings; compose supported primitives, change representations, and remove one capability. Include total recursion evidence and an unsupported recursion case. | Produce an executable artifact and preservation/totality evidence where claimed. Name unresolved oracle/runtime assumptions and failed transport obligations. A declaration of existence alone does not pass. |
| Migration and author work | Port one existing square/stack client and one independent held-out higher-order or dependent client to each candidate interface, retaining a Lean baseline and native mathematical entry points. | Compare shared setup, recurring obligations, diagnostics, build/runtime behavior, proof recovery and maintenance separately. Preserve arbitrary stack tails and the original observations. A measured local improvement can justify scoped adoption; wider migration requires evidence across the affected clients. |

The comparison should include improving Lean's frontend/library interface,
an Agda realization using its relevance discipline, and a setting-aware source
language with checked lowering. They are research alternatives, not adoption
decisions. Existing ownership must remain connected: capability admission
[#481](https://github.com/VladimirMarko/conaled/issues/481), relative evaluators
and recursion [#522](https://github.com/VladimirMarko/conaled/issues/522), oracle
data and gluing [#523](https://github.com/VladimirMarko/conaled/issues/523),
parameter suppression [#546](https://github.com/VladimirMarko/conaled/issues/546),
grade inference [#776](https://github.com/VladimirMarko/conaled/issues/776), and
the finite-evidence runner [#772](https://github.com/VladimirMarko/conaled/issues/772).
The language frontend belongs with
[#36](https://github.com/VladimirMarko/conaled/issues/36); library comparison
and adoption remain under [#235](https://github.com/VladimirMarko/conaled/issues/235).
The [language direction](../language-direction.md#computation-follows-the-observation-and-setting)
records the continuing requirement.

The concrete successors are [#792's setting-relative contract](https://github.com/VladimirMarko/conaled/issues/792)
and [#793's ordinary-observation prototype](https://github.com/VladimirMarko/conaled/issues/793).
The former reuses the capability/evaluator studies above; the latter tests
supported author syntax and checked lowering rather than taking over their
entire research scope. [#794](https://github.com/VladimirMarko/conaled/issues/794)
has completed the cross-family compatibility and independent author comparisons.
[#795](https://github.com/VladimirMarko/conaled/issues/795) retains targeted runtime
and maintenance cost acceptance, including full-sort reuse. Their clients include
[measured stack execution #789](https://github.com/VladimirMarko/conaled/issues/789),
[relational realization #790](https://github.com/VladimirMarko/conaled/issues/790)
and [sorting/head composition #791](https://github.com/VladimirMarko/conaled/issues/791).
[Recursive old/new carrier adapters #796](https://github.com/VladimirMarko/conaled/issues/796)
and [explicit closure code #797](https://github.com/VladimirMarko/conaled/issues/797)
retain separate logical-comparison and operational-lowering acceptance criteria.
The [caller guide](../realization-callers.md) states the approved limited adoption
decision; the original plan does not require every unfinished benchmark campaign
to complete or authorize broader migration.
