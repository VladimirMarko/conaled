# Graded ownership and fusion: preliminary assessment

Research date: 2026-11-30. Local interface baseline:
`2ec9633def3bf43631da4a040b332d4ca02defca`.

The useful next step is a small ownership interpretation and a separately
specified fusion pass, with explicit semantic and resource observations.
The sources do not establish that replacing the current compiler with a
graded language would improve this library. Existing adjoint compilation,
fold fusion and measured execution already supply part of the required work.

## Questions prompted by the video

James Faure's [video](https://www.youtube.com/watch?v=1iPWt1gvT_w) motivates
this investigation. The supplied transcription records criticism of constraint
solving at 01:19, emphasis on fusion at 11:39, and an ownership/linearity
adjunction claim at 01:08. These are research prompts. The transcription and
on-screen reconstructions are not substitutes for the cited papers or an
implementation audit. This note assesses those three technical directions;
it does not adjudicate the video's broader claims about Rust or packaging.

## Fractional uniqueness: the actual contract

Marshall and Orchard's [Functional Ownership through Fractional Uniqueness,
§§3–6](https://starsandspira.ls/docs/fractional.pdf)
separates semiring usage grades from fractional borrowing permissions.
Resource identifiers connect aliases; splitting and rejoining permission
supports temporary sharing. A permission fraction does not identify a disjoint
slice of an array. Mutation requires full permission or the distinguished
unique permission, not an arbitrary positive fraction.

The theorem scope matters. Progress is Theorem 6.6; Theorem 6.7 proves
single-step preservation with a restriction excluding function-containing
reference payloads. The authors discuss deterministic call-by-value evaluation
as a reason the implementation need not impose that same restriction. That
discussion is not the unrestricted preservation theorem. Lemma 6.8 and Theorem 6.9
establish borrow safety under compatible heaps, and Corollary 6.10 states
uniqueness. Section 6 also explicitly leaves full semiring usage accounting
for future work. Thus ownership safety and exact operational usage counting
must not be conflated.

The [author-deposited artifact](https://zenodo.org/records/10797791) and
[appendix](https://zenodo.org/records/10799026) accompany the paper.
Granule's [v0.9.6.0 release notes](https://github.com/granule-project/granule/releases/tag/v0.9.6.0)
identify borrowing support and example programs. Their existence establishes
an implementation to inspect, not a verified compiler or a performance result
for conaled. This investigation has not rebuilt that artifact.

## Mixed graded logic and the adjunction distinction

Vollmer, Marshall, Eades and Orchard's [mGL paper, v2,
§§2–4](https://arxiv.org/html/2401.17199v2) supplies a different contract.
Definition 17 requires a symmetric monoidal adjunction, a symmetric monoidal
closed mixed category, and a strict exponential action of the grade semiring
with its coherence laws. Numerical annotations alone do not supply this model.
Theorem 11 is cut elimination; Theorems 19–20 concern soundness and completeness
of derivation equality, with completeness quantified over all models.
Theorem 22 relates sequent and natural-deduction derivability. These are not
completeness or performance theorems for constraint solving.

[Section 5.3](https://arxiv.org/html/2401.17199v2#S5.SS3) explicitly leaves an
adjoint model of uniqueness, and a calculus unifying uniqueness with linearity,
as further work. It also explains why reversing the displayed composite does
not automatically produce a graded monad: the action is on the wrong side.
The paper therefore does not prove the video's ownership/linearity adjunction.

Locally, [`shiftAdjunction`](../../SquareKit/AdjointModes/Resources.lean)
already proves `Map (down X) A ≃ (X → up A)`, with naturality and triangle
laws. `down` concentrates a type in degree zero; `up` selects the zero fiber.
[`Category.lean`](../../SquareKit/AdjointModes/Category.lean) packages it as a
Mathlib adjunction. This is a real adjunction for the chosen resource model.
Its degree-preserving functions do not track reference identity, heap aliases
or permissions. Replacing a payload while preserving its degree is permitted.

The [two-mode implementation record](mode-based-adjoint-compiler.md) already
states this boundary and its finite multiplicative source fragment. Treat
that implementation as a reusable baseline, not as an ownership model or a
complete mGL model. A proposed graded extension must identify which additional
operations, laws and clients it supplies.

## Type direction does not eliminate grade constraints

The Granule project's [language description](https://granule-project.github.io/granule.html)
states that its bidirectional type checker uses Z3 to discharge constraints.
This directly defeats using Granule as evidence that type-directed checking
eliminates constraint solving. Bidirectional rules organize checking and
synthesis; their grade side conditions can still require a solver.

For conaled, a suitable trial should separate structural typing from grade
arithmetic and measure each. Closed rational arithmetic in a runtime ledger
does not test symbolic grade inference, quantified constraints, solver
timeouts, diagnostics, or decidability for an arbitrary grading algebra.
Any external solver integration would additionally need checked certificates
or another explicit trust contract consistent with the proof audit.

## Fusion: equality, allocation and operational behavior

Coutts, Leshchinskiy and Stewart's [Stream Fusion, §§2–7](https://www.cs.tufts.edu/~nr/cs257/archive/duncan-coutts/stream-fusion.pdf)
uses existential state machines with `Done`, `Skip` and `Yield`, cancels
list/stream conversions, and relies on subsequent compiler optimizations to
remove intermediate stream structures. Filter uses `Skip` to avoid recursion
inside the stepper.

Section 6 explicitly lacks a formal correctness proof and gives a bottom
counterexample to an unrestricted conversion rule. It requires an appropriate
stream equivalence and attention to strictness; streams can differ in `Skip`
positions while yielding the same list. Consequently the paper is not evidence
for universally sound rewriting, guaranteed allocation elimination, or a
theorem that only pure languages admit fusion.

There are later checked sources. [Huffman's HOLCF development](https://isa-afp.org/entries/Stream-Fusion.html)
formalizes lazy lists, streams, their equivalence and compatibility of stream
combinators. [Lochbihler and Maximova's HOL development](https://isa-afp.org/entries/Stream_Fusion_Code.html)
proves conversion-based correctness for finite and coinductive lists and
implements the transformation in the code-generator preprocessor. These give
different semantic and implementation starting points; neither should be
silently identified with conaled's finite-list contract.

Our initial target should state ordered output equality and modeled allocation
separately. Reordering effectful map/filter callbacks can preserve a final sum
while changing the event trace. Eliminating an intermediate list also says
nothing by itself about allocations of closures, iterator objects, retained
input, output structures or a target runtime. Those observations require their
own model and validation.

## Existing local capabilities and the missing work

| Existing interface | Reuse | Missing obligation for this investigation |
|---|---|---|
| [`AdjointModes.Resources`](../../SquareKit/AdjointModes/Resources.lean) and [`Compiler`](../../SquareKit/AdjointModes/Compiler.lean) | No generic linear copy/discard; resource and selected-payload preservation | Per-resource identity, permission ledger, alias provenance and heap transition safety |
| [`OwnedHandle`](../../SquareKit/OwnedHandle.lean), [separation](../../SquareKit/OwnedHandleSeparation.lean), [mode adapter](../../SquareKit/OwnedHandleModes.lean), and [backend](../../SquareKit/OwnedHandleBackend.lean) | Independent owner/live-spent transitions and executable equivalence; separation/frame laws; compiled protocol and bijective slot-layout preservation | Fractional sharing of one resource, split/join provenance, and mutable array payloads; preserve the existing whole-handle clients |
| [`ListFusion`](../../SquareKit/ListFusion.lean) | Fold/scan fusion under reachable-state hypotheses | A syntax transformation with a separately stated allocation observation |
| [`ListInitial.Fusion`](../../SquareKit/ListInitial/Fusion.lean) | Shared initial-algebra argument, recovered in types and presheaves | Applicability to a chosen stream representation and its operational semantics |
| [`ListFoldCompiler.compiled_fusion`](../../SquareKit/ListFoldCompiler.lean) | Reachable-state fold/post fusion across two sound targets | Producer map/filter syntax and a relation between allocation observations; its existing conclusion deliberately concerns values |
| [`Measured`](../../Applications/Resources/Measured.lean) | Separate value and additive resource observations; erasure and reweighting | A justified allocation tariff for the selected implementation |
| [`FoldCompiler`](../../Applications/Resources/FoldCompiler.lean) | Compiled finite folds and explicit primitive/visit costs | New source operations and a proof connecting pre/post-pass observations |

The [recursive-fusion record](recursive-fusion-implementation.md) already
explains which categorical hypotheses the initial-algebra proof uses.
[The correspondence study](curry-howard-correspondences.md) also distinguishes
resource semantics and graded inference through its Calf/Giralf discussion.
[`AdjointModes.Evaluation`](../../SquareKit/AdjointModes/Evaluation.lean) also
already proves soundness, completeness and determinism for its finite
combinator evaluation, then connects it to resource compilation. A heap
extension needs a stronger observation, not another proof of that existing
evaluation contract. The [owned-handle study](operational-owned-handle-modes.md)
goes further: #360 already supplies owner identity, live/spent states, native
separation and frame contracts, and a two-stage representation simulation.
Its two-slot protocol transfers and consumes natural payloads; it does not
split fractional permission or mutate array payloads. Modes preserve the
protocol when supplied its transition evidence; they do not statically reject
every invalid handle program. Extend those contracts and retain their direct
interface. These records prevent treating all grading, ownership or fusion work
as a new foundation.
The [preservation inventory](preservation-contract-inventory.md) remains the
shared map of interpretation contracts.

## Bounded experiments and follow-up acceptance

The preliminary probes are executable Python models, not Lean theorems or a
static ownership checker. Their role is to expose missing observations before
selecting a formalization. The [experiment record](../../experiments/graded-ownership/README.md)
gives exact commands, bounds, outcomes and exclusions.

1. **Permission interpretation.** Model named resources, exact rational
   shares and consumed handles. Check split/rejoin, read sharing and exclusive
   write recovery. Reject cross-resource joins, stale handles, duplicate
   handles and writes while another positive share is live.
   A later Lean version must derive safety from transitions and a heap
   compatibility invariant; assuming that invariant anew at every step would
   leave the central theorem unproved.
2. **Mutation client.** Use two independently identified arrays and compare
   the final values with an immutable specification. Include unequal arrays
   and alias-confusion controls. Passing this client supports the chosen
   model only; it does not establish spatial borrowing, higher-order heap
   safety, concurrency, foreign-pointer safety or compiler preservation.
3. **Fusion pass.** Compare finite map/filter/fold composition with a direct
   worker, retain ordered observations, and count only the named intermediate
   element slots. Include empty inputs, duplicates and effect-order failures.
   A follow-up should prove the source rewrite and the allocation relation
   through existing fold/resource interfaces before making backend claims.

Keep ownership and fusion follow-ups separate: each can deliver useful results
without assuming the other. The existing
[#109 recursion/fusion workstream](https://github.com/VladimirMarko/conaled/issues/109)
already contains the broader compiler objective; completed #252 supplies the
initiality result, #218 the compiled finite-fold fusion contract, and #360 the
owned-handle protocol and its mode/representation connections. Use a bounded child task for the selected producer
transformation and its measured observations.
An ownership follow-up should name a concrete missing heap contract and connect
to the existing owned-handle and mode implementations, rather than rebuilding
identity, consumption, frame laws or degree preservation. Any later mGL adoption decision should require a
checked graded model, a useful client and recovery of existing contracts.
