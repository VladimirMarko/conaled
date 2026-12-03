# Executable realizations of composable squares

Investigation for [#781](https://github.com/VladimirMarko/conaled/issues/781),
against Lean `v4.35.0` and repository baseline `c1338894`. The
[isolated experiment](../../experiments/executable-realization/Realization.lean)
keeps a complete mathematical square in `Erased` and retains an executable
value for a selected observation. The original experiment established bounded first-order reuse with explicit
primitive realization evidence. Its generic interface and stack adapter were
subsequently integrated in [#782](stack-realization.md);
[#783](executable-higher-order.md) added recursive executable function carriers
for the existing simply typed source language. The experiment below retains its
original scope and validation; the existing enriched mathematical carrier remains
available.

## Mathematical contract and recovery

The generic `Realization observe` contains an erased model, a retained value,
and an equality between that value and the selected observation of the model.
The square specialization `Top A B` selects `Square.impl`; this is a local
execution choice. The erased model still contains both horizontal arrows and
their commuting proof, over the original `Rep` objects. Nothing in the generic
interface declares an arrow permanently executable or permanently erased.

`retain` and `recover` connect the specialization to
[the current squares](../../Squares.lean), with two logical round trips.
`recover` is noncomputable. Applying `retain` to an arbitrary noncomputable
square does not manufacture executable code: its selected edge is still a
value demanded by the compiler. A caller must construct a retained executable
value with its equality certificate, or provide another checked realization.
The original decoding functions remain arbitrary; no injectivity, surjectivity,
inverse, or equality of the two carriers is required.

`horizontal` composes retained functions and uses `Squares.compose` inside the
erased model. `vertical` retains the first square's selected function and uses
`Squares.vertical` for the mathematical model. Its next square and extensional
middle-edge agreement are required only mathematically. The middle edge can
therefore be the lower edge of one square and the upper edge of the next without
being executed. Selecting that edge for subsequent execution is a separate
request for executable evidence.

`recover_retain` and `retain_recover` prove both logical round trips.
`recover_horizontal` and `recover_vertical` identify the recovered squares with
the existing operations. `horizontal_identity`, `identity_horizontal`,
`horizontal_assoc`, `vertical_identity` (unit below), `identity_vertical`
(unit above), `vertical_assoc`, and `interchange` prove equality of complete
Lean realizations. Their proofs compare full mathematical squares and selected
functions; proof irrelevance identifies certificates. `Indexed.toTop_horizontal`
and `Indexed.toTop_vertical` preserve these operations when comparing the
indexed presentation, and `stagedHorizontal_eq` checks the staged variant.
These are not claims about pointer identity, generated-code equality, or costs.

The generic interface is exercised by two square observations (`impl` in
`Top`, `spec` in `middleEvidence`) and a separating Boolean-model example.
`observation_does_not_recover_model` proves that equal retained values can
belong to distinct models. Erased logical data therefore matters to full-model
recovery even when runtime observation loses that information. The type
`Realization` does not guarantee that each inhabitant compiles: a noncomputable
value can inhabit it mathematically. Concrete execution checks remain necessary,
including for noncomputable decoding functions passed through combinator
parameters; this experiment does not test every such instantiation.

## What the pinned compiler provides

Lean's [`Erased` source](https://github.com/leanprover/lean4/blob/v4.35.0/src/Init/Data/Erased.lean)
defines the container using a predicate and existence proof. `mk` is
`macro_inline`; `out` uses `Classical.choose` and is noncomputable. The theorems
`out_mk` and `mk_out` establish logical recovery in both directions. Compiled
erasure forgets the hidden value. Recoverability in Lean's logic therefore does
not mean recoverability from the runtime representation.

The compiler's
[`ToLCNF` translation](https://github.com/leanprover/lean4/blob/v4.35.0/src/Lean/Compiler/LCNF/ToLCNF.lean)
erases proofs and predicates and rejects relevant uses of `Erased.out`.
`visitCtor` permits noncomputable constructor parameters because a later pass
erases those parameters. Ordinary applications process their arguments without
that exemption. This explains why a specification-indexed constructor can work
while a combinator passing the same noncomputable index can fail. The exact
boundary is tested below; indexing alone is not an execution guarantee.

[`@[csimp]`](https://github.com/leanprover/lean4/blob/v4.35.0/src/Lean/Compiler/CSimpAttr.lean)
accepts a proved constant equality `@f = @g` and replaces occurrences during
subsequent compilation. It can supply an executable definition for a particular
noncomputable constant without changing the logical definition. It requires
named constants and a theorem with no parameters. By comparison,
[`@[implemented_by]`](https://github.com/leanprover/lean4/blob/v4.35.0/src/Lean/Compiler/ImplementedByAttr.lean)
does not check equivalence; that mechanism is not evidence for this experiment.
The experiment must audit the axioms of any replacement theorem and must not
install a purported executable replacement for arbitrary `Erased.out`.

## Equivalent presentations and caller effort

The comparison must retain the same complete square and the same selected
function. An interface that forgets the unselected edge is a weaker contract.

| Presentation | Caller supplies | Composition and recovery | Limitation |
| --- | --- | --- | --- |
| Existing `Square` | Two edges and commutation proof | Existing horizontal/vertical operations; both edges are fields | Noncomputable data can prevent direct package execution. |
| Erased model plus selected value | Full square, executable selected value, equality certificate | Generic realization operations retain the complete mathematical square | Logical recovery does not execute an erased edge; primitive correctness is still required. |
| Full-square-indexed certificate | Full square as index, selected value, equality certificate | The same model contract is available through the index | Constructor erasure does not ensure combinator arguments are irrelevant; test the application boundary. |
| Checked staging or simplification | Executable replacement and checked equality, or a staged expression exposing irrelevant positions | Reuses the selected contract when its equality is proved | Extra library setup and compiler-sensitive boundaries; no algorithm for arbitrary noncomputable functions. |
| Explicit target code | Source term, target operations and primitive semantics/correctness | Existing compiler preservation and target execution | Requires a supported source/target fragment and executable primitive interpreter. |

The paired callers in [Examples.lean](../../experiments/executable-realization/Examples.lean)
share `incrementModel`, `upperModel`, and `lowerModel`. Each model supplies two
arrows and one commutation proof. `increment` and `indexedIncrement` each supply
one primitive executable function and one equality certificate; neither derives
an algorithm from choice. Their horizontal composites each require one
composition call, no new primitive body, and no per-program extraction proof.
`runTwice` and `runIndexed` each project and apply the composed value. The
optional example equalities check contracts; execution does not consume them.

For vertical pasting, both callers supply one top realization, the same lower
square, and one extensional middle-edge proof. Neither supplies an executable
lower square. `pasted` and `indexedPasted` each make one vertical call and their
runners only project/apply. Separately executing the middle needs one new value
(`n + 2`) and its equality proof in `middleEvidence`; that is an additional
primitive realization obligation, not extraction from erased data.

Library setup is separate: the erased route defines the generic three-field
certificate, two square operations, recovery, and laws. The indexed route defines
a two-field certificate and its operations/adapters; horizontal composition
needs `stagedHorizontal` to expose the same constructor before relevance
checking, and indexed vertical composition is `macro_inline`. The checked
`csimp` alternative adds two named constants and one equality theorem for the
chosen successor. These counts describe these source cases, not a productivity
benchmark. None eliminates primitive mathematical correctness work.

## Execution, controls and higher-order scope

From a clean checkout with the pinned development shell, run:

```sh
direnv exec . experiments/executable-realization/check.sh
```

An optional argument names a **new** artifact directory. The script compiles
`Squares` and the experiment from source into that directory, without Lake or
shared acceptance artifacts. It records input hashes and Lean's version, checks
all positive examples and four exact `#guard_msgs` negative diagnostics, audits
every safe declaration in those four imported modules (including generated and
private declarations), emits C, links it with `leanc -O2`, and compares native
and Lean-interpreter output. Only `propext`, `Classical.choice`, and `Quot.sound`
are permitted by the audit; user-written unsafe declarations are rejected.
The harness itself is trusted verification code, not a formal proof of Lean's
compiler or runtime. This isolated experiment is outside the integrated build.

The complete expected execution output is:

```text
horizontal=42 vertical=41 recovered-middle=42 indexed=42 indexed-vertical=41 higher=42 csimp=41
```

The retained `Negative.lean` diagnostics distinguish four failures:

- `badMiddle` requires `Erased.out` at runtime and is rejected specifically for
  recovering an erased variable.
- `badRetain` passes `incrementModel` to an ordinary retention function and is
  rejected for dependence on that noncomputable definition.
- `badIndexed` passes the same index through ordinary `Indexed.horizontal` and
  is rejected for dependence on `incrementModel`. `stagedHorizontal` succeeds
  under the same full-square contract, without a per-program extraction proof.
- `badHigher` retains `originalClosure` inside its executable result and is
  rejected for dependence on that noncomputable closure.

The script preserves full `Realization.c`, `Examples.c`, and `Squares.c`, plus
`inspection.txt` containing selected generated function bodies. On Lean 4.35.0,
`horizontal___redArg` composes the two retained closures; `vertical___redArg`
retains the first closure, with reference-count handling but no lower-edge
call. `runTwice` and `runPasted` project that closure and apply it. The indexed
runner calls two successor operations; its vertical runner calls one.
`runCsimp` contains natural-number addition by one. Neither `Realization.c` nor
`Examples.c` contains `Erased_out`, `Classical_choose`, the noncomputable model
symbols, `chosenAdd`, or `chosenStaged`. The script checks their absence and
retains the inspected bodies. Symbol absence complements actual execution;
it is not a universal erasure theorem or a proof that arbitrary runtime
representations coincide.

| Requirement | Retained evidence |
| --- | --- |
| Generic observation and current-square recovery | `Realization`, `Top`, `middleEvidence`, Boolean information-loss control, both round trips. |
| Horizontal composition | `horizontal`, `recover_horizontal`, direct `runTwice 40 = 42`; matched indexed contract. |
| Vertical composition and relative roles | `upperModel` decodes by ×2, `lowerModel` by ×3; chosen +2 and twice chosen +1 agree extensionally; `pasted` decodes by ×6 and runs successor. |
| Laws and observation contracts | Both units on both axes, both associativities, interchange, and indexed operation preservation as full Lean-value equalities. |
| Irrelevant noncomputable data | `runTwice`, `runPasted`, native output and retained C. |
| Relevant erased data | `badMiddle` rejection; `middleEvidence.value 40 = 42` with separately supplied evidence. |
| Indexed and staged comparison | `indexedIncrement`, `badIndexed`, `stagedHorizontal_eq`, `indexedPasted` and matching native output. |
| Higher-order boundary | `badHigher` rejects retained `FunctionRep` data; `runHigher` applies a selected certified function. Full lambda/closure translation was outside this experiment; see the subsequent [#783 result](executable-higher-order.md). |
| Trust and reproducibility | Fresh isolated source compilation, exhaustive transitive-axiom audit, exact diagnostics, native/interpreted checks, hashes and generated C. |

A `Classical.choose` definition equal to successor denotes a computable function.
Its rejection demonstrates a Lean definition/packaging boundary. This experiment
does not prove that such a function is mathematically noncomputable in the
partial-recursive, Turing, or any other named computational model. A negative
compiler result alone is not a model-relative impossibility theorem. The same
distinction applies to an abstract sorting specification: retain its sorting
correctness and existence/uniqueness assumptions rather than claiming to prove
them through successful execution.

[`Squares.FunctionRep`](../../Squares.lean) stores both functions in a product
inside a subtype. The proof is erasable, but the semantic function remains
data. `Squares.curry` constructs that semantic function in its result carrier.
Erasing the surrounding square does not erase this nested field when the selected
result is the complete enriched function value. A separately selected application
observation or a different function representation needs its own correctness
contract. In particular, the existing `no_boolean_identity_square` obstruction
rules out treating arbitrary runtime functions as compatible with arbitrary
decoders. No universal higher-order decoder is claimed. `runHigher` demonstrates function
passing and application of the selected representation; it does not implement
`curry`, environment capture, or the exponential universal property for it.

## Compatibility and adoption

[`Compiler.lean`](../../Compiler.lean) already separates target operations,
semantic soundness and the `compile_sound` theorem. Its `Certified` package is
specification-indexed. This experiment can inform an execution-facing adapter;
it does not invalidate that preservation theorem or establish that every
noncomputable semantic argument disappears from all compiler applications.

[`SquareCompiler`](../../SquareCompiler.lean) instantiates the compiler using
the existing enriched square exponential and explicitly disclaims a general
erasure theorem. Preserve `compile_commutes`, arbitrary base decoding, and its
current higher-order contract. A replacement executable function carrier must
justify lambda/application behavior and reuse these semantic results under the
appropriate observation relation.

[`StackMachine`](../../Applications/Stack/Machine.lean) already has explicit
typed `Program` values, `run`, and correctness for every stack tail. Its
certificate also stores a semantic `spec` field. The inspectable code is a
useful execution representation, but the entire certificate is not thereby
erased. [ADR 0006](../adr/0006-stack-machine.md) restricts that backend to the
implemented first-order fragment and makes arbitrary-tail preservation part of
its contract. Any adapter should retain that stronger contract.

The bounded adoption is complete. [#782](stack-realization.md) promoted the
generic interface and reused the existing first-order stack compiler with
arbitrary-tail correctness. [#783](executable-higher-order.md) reused the existing
simply typed compiler with recursively represented executable functions, lambda
capture, application and complete logical function recovery. Both retained
independent caller trials, negative controls and native execution evidence.
These results extend the original experiment without changing its claims.

## Continuing work

The supported library routes require supplied primitive realizations. They do
not yet meet the [language requirement](../language-direction.md#computation-follows-the-observation-and-setting)
that ordinary projection and composition avoid irrelevant noncomputable data
without author-managed packaging. Nor do they establish a universal relevance
analysis or a replacement for arbitrary dependent function carriers.

The [setting-relative research report](setting-relative-computability.md) records
primary-source comparisons and discriminating trials. Continuing library
assessment belongs to [#235](https://github.com/VladimirMarko/conaled/issues/235),
author language to [#36](https://github.com/VladimirMarko/conaled/issues/36), and
capability/admission contracts to
[#481](https://github.com/VladimirMarko/conaled/issues/481). The original
first-order adapter and simply typed closure follow-ups are completed results,
not outstanding work assigned to the historical #8 parent. Wider migration
requires new clients preserving their full contracts and evidence of reduced
recurring author obligations.

| Successor | Concrete outcome |
|---|---|
| [Measured stack #789](https://github.com/VladimirMarko/conaled/issues/789) | Connect selected code to measured execution and compositional budgets. |
| [Relational client #790](https://github.com/VladimirMarko/conaled/issues/790) | Preserve a real relational/enclosure contract without demanding irrelevant semantic data. |
| [Sorting and head #791](https://github.com/VladimirMarko/conaled/issues/791) | Execute the motivating composition using proved sorting machinery and an independent specification. |
| [Setting-relative contract #792](https://github.com/VladimirMarko/conaled/issues/792) and [observation prototype #793](https://github.com/VladimirMarko/conaled/issues/793) | Establish compositional capability evidence, then ordinary projection/composition with checked lowering and diagnostics. |
| [Compatibility/author trial #794](https://github.com/VladimirMarko/conaled/issues/794) and [runtime/maintenance trial #795](https://github.com/VladimirMarko/conaled/issues/795) | Compare preserved contracts and recurring costs before wider migration. |
| [Recursive carrier adapters #796](https://github.com/VladimirMarko/conaled/issues/796) and [explicit closure code #797](https://github.com/VladimirMarko/conaled/issues/797) | Extend the higher-order result along separately stated logical and execution contracts. |
