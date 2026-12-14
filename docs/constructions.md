# Reusable constructions

Look up the task before building a new instance or reproving a law. Follow the
Lean link to inspect the hypotheses, then compare the client with your intended
statement. Reuse the shared proof when it fits. If it would strengthen an
assumption or lose an observation, keep the distinction explicit.

This is a selection. If a task is missing, search [SquareKit](../SquareKit/),
[domain libraries](../Applications/), [checked clients](../Examples/) and
Mathlib using the operation and its laws. Follow the imports of a nearby client.

- [Categories and descent](#categories-and-descent)
- [Models and dependent types](#models-and-dependent-types)
- [Geometry and integration](#geometry-and-integration)
- [Algorithms and data structures](#algorithms-and-data-structures)
- [Compilers and interpretations](#compilers-and-interpretations)
- [Maintenance and review](#maintenance-and-review)

## Categories and descent

| Task | Lean entry point and scope | Checked use |
|---|---|---|
| Compare pullback and postcomposition (mixed base change) | [`MixedBaseChange.comparison`](../SquareKit/MixedBaseChange.lean) works for a functor between categories with pullbacks. Use [`MixedBaseChange.iso`](../SquareKit/MixedBaseChange.lean) with pullback preservation. | [Recover the geometric comparison](../Examples/MatesBaseChange.lean) |
| Extend scalars through an algebra pullback | [`TensorPullback.equiv` with `TensorPullback.bijective_of_basis` or `TensorPullback.bijective_of_flat`](../SquareKit/TensorPullback.lean) preserves the actual projections and parameter map. Supply a basis over a commutative semiring or flatness over a commutative ring. | [Polynomial, rational and mod-two cases](../Examples/TensorPullback.lean) and [comparison](research/tensor-pullback.md) |
| Transport a dependent product through pasted adjoint squares (mates) | [`AdjointSquareTransport.curry_paste` and `AdjointSquareTransport.uncurry_paste`](../SquareKit/AdjointSquareTransport.lean) transport selected arrows given the adjunctions and squares. Use [`AdjointSquareTransport.mate_paste`](../SquareKit/AdjointSquareTransport.lean) for equality of the whole comparison. | [Transport a varying finite value](../Examples/MatesBaseChange.lean) and [scope of the laws](research/mates-base-change-reuse.md) |
| Prove transition and cocycle laws on split display overlaps (Čech descent) | [`pullTransition_eq`, `pullTransition_diagonal` and `pullTransition_comp`](../SquareKit/SplitSheafCechTransition.lean) apply to singleton descent data before evaluation. Effective descent still needs covering evidence. | [Sheaves](../SquareKit/SplitSheafStack.lean), [torsors](../SquareKit/SheafTorsorStackDescent.lean) and [groupoid bundles](../SquareKit/SheafGroupoidBundleStackDescent.lean) |

## Models and dependent types

For a new model, start with the [ten-layer comparison](research/model-construction-layers.md).
Its **Share** column identifies existing proofs. **Automate** describes proposed
assistance. For a new preservation family, check the
[contract inventory](research/preservation-contract-inventory.md).

| Task | Lean entry point and scope | Checked use |
|---|---|---|
| Classify presheaf families (representable coding and decoding) | [`System.code` and `System.code_reindex`](../SquareKit/Internal/RepresentableClassification.lean) use data with identity and composition laws for restriction. Supply evaluation evidence for the family comparison. Chosen fillers remain model-specific. | [Both native adapters](../Examples/SharedRepresentableClassification.lean) and [classification boundaries](research/shared-representable-classification.md) |
| Fill a dependent sum (Sigma filling, Σ boxes) | [`SequentialFilling.Problem` and `SequentialFilling.Substitution`](../SquareKit/Internal/Cubical/SequentialFilling.lean) combine component fillers, pairing and transport laws to derive boundary and uniformity. Boundary witnesses here live in Prop. | [De Morgan](../SquareKit/Internal/Cubical/SumFilling.lean) and [Cartesian](../SquareKit/Internal/Cubical/CartesianDependentFilling.lean) adapters, [cap and face tests](../Examples/SharedSigmaFilling.lean) and [proof scope](research/shared-sigma-filling.md) |
| Recover a classified sum under substitution (reindexing) | In the mixed model [`LocalCode.pre`](../SquareKit/Internal/Cubical/SmoothDisplayCode.lean) pastes a pullback with an existing code to recover composition and patching. For composition alone use [`DisplayCode.pre`](../SquareKit/Internal/Cubical/SmoothDisplayCode.lean). Native models restrict the original family isomorphism with `Functor.isoWhiskerLeft`. For the separate code equality use [`System.code_reindex_comp`](../SquareKit/Internal/RepresentableClassification.lean). | [Smooth constructors](../Examples/SmoothConstructorCode.lean) and [standalone comparison](research/sum-recovery.md) with [native](../experiments/sum-recovery/Native.lean) and [mixed](../experiments/sum-recovery/Mixed.lean) probes |
| Compare smooth code paths with internal equivalences | [`Mixed.Decoding.univalence`](../SquareKit/Internal/Cubical/SmoothUnivalence.lean) and [`filled_univalence`, `forget_transport` and `forget_equivalence`](../SquareKit/Internal/Cubical/SmoothFilledUnivalence.lean) give both inverse homotopies for arbitrary endpoint pullbacks of the local and filled decoders and compare transport after dropping patches. [`LineTransport.apply`](../SquareKit/Internal/Cubical/SmoothPathToEquiv.lean) computes the represented function. | [Scalar involution, moving contraction and successive restrictions](../Examples/SmoothUnivalence.lean) and [scope](research/smooth-univalence.md) |
| Compose structure preservation, including contravariant fields | Use [De Morgan `preservesComp`, `preservesCompWith`](../SquareKit/Internal/Cubical/NativePreservationComposition.lean) or [Cartesian `preservesComp`, `preservesCompWith`](../SquareKit/Internal/Cubical/CartesianNativePreservationComposition.lean) in the description grammar. Use `preservesComp` with two witnesses and lawful final filling. For a separately supplied composite equivalence, `preservesCompWith` needs lawful filling at both endpoints. | [Double swap in both models](../Examples/NativeStructureIdentity.lean) |

## Geometry and integration

| Task | Lean entry point and scope | Checked use |
|---|---|---|
| Reduce polynomials in the rank-15 Weil algebra and change coefficients | [`WeilFifteen.presentation`, `WeilFifteen.coordinates_mul` and `WeilFifteen.encode_change`](../Applications/Orbifolds/WeilFifteen.lean) compute in the ten-relation quotient over any commutative ring. Numerical rank assumes a nontrivial ring. | [Reduction modulo two and three](../Examples/WeilFifteen.lean) and [modal assumptions](research/weil-fifteen.md) |
| Reduce a formal chart and test mixed smooth maps | [`FormalOpen.adj`, `FormalOpen.reduction_map` and `FormalOpen.overlap_pullback`](../SquareKit/FormalOpen.lean) use a split nil thickening of a principal Euclidean open. All smooth maps of the presentations are allowed. | [Displacement by ε and overlap lifting](../Examples/FormalOpen.lean) |
| Extend and restrict simplicial presheaves along ordinary charts | [`FormalOpen.leftFullyFaithful`, `FormalOpen.rightFullyFaithful` and `FormalOpen.recover`](../SquareKit/FormalOpenKan.lean) compare left Kan extension and evaluation on reduced stages before sheafification. | [Line and mapping comparisons](../Examples/FormalOpen.lean) and [scope](research/formal-open-reduction.md) |
| Recover local arrow labels of a proper étale anchor | [`LocalBranches.compact_bisections`, `Diagram.labels` and `Diagram.labels_restrict`](../Applications/Orbifolds/BranchLabels.lean) give ordinary endpoint fibers as predicates on branches, with Hausdorff arrow space and Hausdorff compactly coherent endpoint product for the compact-preimage criterion. | [Disk, empty and ineffective fibers](../Examples/BranchLabels.lean) |
| Recover affine transporters and stabilizers from labels | [`Affine.labelEmbedding` and `Affine.mem_range_integralLabel`](../Applications/Orbifolds/IntegralAffine.lean) use cancellation at each labelled image. Over a characteristic-zero ring the label occurs iff the displacement belongs to the lattice. | [Ineffective action, sign and period tests](../Examples/OrbifoldCoordinates.lean) |
| Change the period basis of a complex lattice and lift a modular arrow | [`ModularLine.pull_period` and `ModularLine.liftEquiv`](../Applications/Orbifolds/ModularLine.lean) compare integer coordinates and recover the fiber condition for SL₂(ℤ) over the upper half-plane. | [Central loop calculation](../Applications/Orbifolds/ModularLine.lean) and [half-period](../Examples/OrbifoldCoordinates.lean) |
| Exclude injective natural tangent comparisons from infinite to finite products | [`ProductTangent.coordinates`, `ProductTangent.linearOfNatural` and `ProductTangent.no_finite_chart`](../Applications/Orbifolds/ProductTangent.lean) use the zero fibers on square-zero probes and compatibility with axes, diagonal and scaling. | [Finite sampling](../Applications/Orbifolds/ProductTangent.lean) and [geometric scope](research/orbifold-coordinates.md) |
| Realize a Weil algebra as a finite smooth presentation | [`Augmentation.toSmooth`, `Augmentation.equivalence` and `Coordinates.arrows`](../SquareKit/WeilPresentation.lean) use a nilpotent real augmentation and finite presentation. Finite dimension suffices for existence over a point. | [Rank-15 probe](../Examples/WeilProbes.lean) and [presentation argument](research/formal-open-reduction.md#weil-probes-over-a-point) |
| Test based étale lifting into an infinite product of lines | [`FormalTangents.glue_axes` and `FormalTangents.no_based_lifts`](../Applications/Orbifolds/FormalTangents.lean) glue dual points with a common scalar and rule out unique dual lifts together with two-direction existence from a finitely presented chart. | [Line, countable product and scalar extension](../Examples/WeilProbes.lean) and [scope](research/formal-open-reduction.md#the-obstruction-on-actual-chart-arrows) |
| Integrate over finite group orbits (quotient measure, fundamental domain) | [`FiniteQuotient.measure`](../SquareKit/FiniteQuotientIntegral.lean) normalizes by the full group order. For a measurable action preserving the measure, [`FiniteQuotient.fundamental_measure`](../SquareKit/FreeQuotientIntegral.lean) uses a fundamental domain. A choice of orbit representatives alone can miss stabilizers. | [Disk area](../Examples/QuotientArea.lean) and [angle doubling and stabilizer obstruction](../Examples/FreeQuotientIntegral.lean) |
| Change the cutoff on an étale presentation | [`EtaleIntegral.Local.charts` and `EtaleIntegral.exchange`](../SquareKit/EtaleIntegral.lean) count arrows on measurable bisections. [`EtaleIntegral.cutoff_map`](../SquareKit/NativeMoritaIntegral.lean) compares supplied normalized weights for invariant observables. | [Two overlapping intervals](../Examples/EtaleIntegral.lean) |
| Transport an integral across an étale bibundle | [`EtaleIntegral.recover_bases`, `EtaleIntegral.bibundle_map` and `EtaleIntegral.tensor_map`](../SquareKit/NativeMoritaIntegral.lean) use local pullback of a common density along both principal anchors. | [Finite quotients, identity and composition](../Examples/MoritaIntegral.lean) and [hypotheses](research/morita-integration.md) |

## Algorithms and data structures

| Task | Lean entry point and scope | Checked use |
|---|---|---|
| Store a dependent function in a uniform table | [`Representation.Dependent.meaning` and `lookup_tabulate`](../Applications/Memoization/Dependent.lean) require a representation of functions and a stored key matching each lookup. Equality follows from all observations within one layout. | [Same answers in different layouts](../Examples/ChoiceFamilies.lean) and [triangular tables](../experiments/held-out-language/Families.lean) |
| Transfer lookup after a sequence of writes (maps, dictionaries) | [`TotalTable.Laws.setAll_agrees`](../Applications/Search/OrderedMap/TotalTable.lean) needs valid starting tables with equal observations and the table laws. It compares lookups independently of representation and cost. | [Functions and association lists](../Examples/TotalTables.lean) |
| Preserve a selected queue position through rotation and edits | [`turn_related`, `execute_selected` and `rotate_preserves`](../Applications/Sequences/CursorRotation.lean) use a FIFO simulation and a size law to transport the dependent ordinal, including the end. Rotating the underlying queue before resizing avoids transient clipping. | [Two layouts and rejected reset](../Examples/CursorLayouts.lean), [named programs](../Examples/NamedCursor.lean) and [ordinal policy](research/language-programme/cursor.md) |
| Change queue representation (FIFO command sequences) | [`Simulation.client_empty`](../Applications/Sequences/AbstractFIFO.lean) transports client results from related operations starting at empty. For costs use the separate resource contracts. | [Lists and symmetric lists](../Examples/AbstractFIFO.lean), [resource contracts](../Applications/Resources/FIFOContracts.lean) and [cost clients](../Examples/FIFOContracts.lean) |
| Check compactness in arbitrary RCA₀ models | [`forward` and `bounded`](../experiments/monitor-rca/Monitor.lean) need internal hereditary rows and passing levels. The first uses WKL, the second a common stability bound. Requires the [isolated arithmetic environment](research/language-programme/subsystem.md). | [Formula specialization](../experiments/monitor-rca/Instances.lean), [reversal](../experiments/monitor-rca/Reversal.lean) and [computable countermodel](../experiments/monitor-rca/Countermodel.lean) |
| Turn finite monitor witnesses into one infinite Boolean trace | [`Compactness.compactness_iff_paths` and `Compactness.common_of_uniform_width`](../SquareKit/Temporal/Compactness.lean) separate arbitrary horizons from one fixed bound. The path principle gives existence only. | [Finite inverse systems and silence tests](../Examples/MonitorCompactness.lean) and [coding limits](research/language-programme/compactness.md) |

## Compilers and interpretations

| Task | Lean entry point and scope | Checked use |
|---|---|---|
| Suggest an editable proof and expose missing premises | [`Discovery.request` and `Answer.closed`](../experiments/recovery-search/Discovery.lean) search a finite rule list by depth. Valid rules entail a closed goal, but the printed expression still needs independent law replay. | [Dependent sum controls](../experiments/recovery-search/Controls.lean), [wrong projection](../experiments/recovery-search/boundary/Trial.lean) and [experiment limits](research/language-programme/inference.md) |
| Lift primitive correctness to all first-order terms (relational interpretation) | [`FirstOrderRelations.compile_preserves`](../SquareKit/FirstOrder.lean) takes a base relation, certified primitives and related inputs. The result preserves that relation, which can express enclosure without exact decoding. | [Rational intervals enclosing real values](../Applications/Intervals/ExactArithmetic.lean) and [`FlagPacket.two_values` ruling out a flag computation](../Examples/FlagPacket.lean) |
| Interpret open packet bindings after programs are written | [`Uniform`, `Hom.shiftedMap` and `Code.execute`](../Examples/FinalPacket.lean) compare interpreters preserving both selections and binding. | [Journal under substitution and stack execution](../Examples/FinalPacketLate.lean), [failed action on cached results](../Examples/FinalPacketControls.lean) and [author trial](research/language-programme/final-packets.md) |
| Translate simultaneous substitution under packet binders | [`Sub.lower_lift`, `Body.quotation` and `Body.execute`](../Examples/ContextualPacket.lean) use ground slots, successor and doubling with two selections and index binding. Execution preserves an arbitrary stack tail. | [`faithful`, `swap_twice` and `stack`](../Examples/ContextualExchange.lean) and the [LF exchange and zero obstruction](research/language-programme/exchange.md) |
| Recover a late interpretation from exact packet quotation | [`Code.quote_reflects` and `encode_decode`](../Examples/FinalPacketComparison.lean) use injectivity of this emitter on the three-constructor image and uniformity. This gives uniqueness, without an inverse parser. | [`journal_of_quotation` and `staged_once`](../Examples/FinalPacketControls.lean) and [a journal invisible in the selected packet](../Examples/FinalPacketLate.lean) |
| Compare two ordinary interpretations on related inputs | [`FirstOrderRelations.eval_related`](../SquareKit/FirstOrderComparison.lean) reads both sides of the relational compiler as ordinary evaluations, given related primitives. | [`FiniteTheory.Laws.preserves`](../Examples/FiniteTheory.lean) and [a composed signal comparison](../Examples/TheoryClients.lean) |
| Obtain a legal middle input between related endpoints | [`Transports.admits`](../Examples/TheoryRelations.lean) needs input transport on both edges, related states, related choices and a legal left input. It needs no operation or output laws. | [`Shades.admitted` restricts the source and `gap` shows the original failure](../Examples/RelationClients.lean) |
| Compose comparisons between finite models of different sizes | [`Link.Preserves.via`](../Examples/FiniteTheory.lean) pastes [`existentialSquare`](../SquareKit/RelationComposition.lean) using the common intermediate run. [`Path.Bridge.results` and `Path.results`](../Examples/TheoryRelations.lean) track a specified legal bridge and all admitted inputs with the relevant closure proofs. | [Identical endpoint relations with different admissions](../Examples/RelationClients.lean) and [matrix files](research/language-programme/relations.md) |
| Compare named finite models through intermediate interpretations | [`FiniteTheory.Chain.preserves` and `Query.guarantee`](../Examples/TheoryReplay.lean) compose primitive laws on equally labelled values and check legal selections at the endpoints. | [The middle answer may be illegal](../experiments/theory-files/Counterexample.lean) and [a factored proof](../experiments/theory-files/Factor.lean) |
| Certify legal selections throughout a finite route | [`Query.pipeline_iff`](../Examples/TheoryMaps.lean) adds closure at every middle model to the endpoint requirements. [`Failure.reject`](../Examples/TheoryAdmission.lean) replays an illegal selection or input change. | [`AdmissionClients.pipeline`](../Examples/AdmissionClients.lean) and [source-level counterexamples](research/language-programme/admission.md) |
| Reindex an admitted finite choice | [`AsDisplay.valid_iff` and `AsDisplay.reindex`](../Examples/TheoryDisplay.lean) compare changes of finite environments with maps of natural-number displays. [`Change.Valid.restrict`](../Examples/TheoryMaps.lean) needs a bound comparison to return to the original fiber. | [`AdmissionClients.old_bound_fails` and two orders of composition](../Examples/AdmissionClients.lean) |
| Recover primitive compatibility from open programs with two inputs | [`Link.laws_iff`](../Examples/FiniteTheory.lean) tests all related inputs, even outside the limits. For a signature with constants require a related pair. [`preserves_iff_laws`](../Examples/TheoryClients.lean) supplies one for shared labels. | [`Signals.endpoint_laws`](../Examples/TheoryClients.lean) and [`empty_gap`](../Examples/RelationClients.lean) |
| Recover primitive equations from correctness on all open first-order terms | [`FirstOrderReversal.correct_iff_primitive`](../SquareKit/FirstOrderReversal.lean) fixes a lawful reference denotation. For necessity alone [`ProbeCommutes`](../SquareKit/FirstOrderReversal.lean) suffices. | [Stack execution and two failures without compatibility](../Examples/FirstOrderReversal.lean) and [scope](research/language-programme/reversal.md) |
| Compile to typed bytecode while preserving an arbitrary stack tail | [`StackMachine.compile_correct`](../Applications/Stack/Machine.lean) takes primitive meanings and a typed source term. Use the execution theorem for the tail guarantee, which [`StackMachine.compileSquare`](../Applications/Stack/Machine.lean) forgets. | [Arithmetic with updates and enclosures](../Examples/ArithmeticPipeline.lean) and [further compiler clients](../APPLICATIONS.md) |
| Recover a selected dependent result from ordinary products | [`LanguagePacket.lower_correct` and `LanguagePacket.execute`](../Examples/LanguagePacket.lean) lower the single-input packet fragment through the first-order stack compiler. The constructor selects its index. For a separate input in the computed fiber use [`IndependentPacket.withPayload` and `IndependentPacket.execute`](../Examples/IndependentPacket.lean). | [`LanguagePacket.replay` and both substitution orders](../Examples/LanguagePacket.lean) and [`IndependentPacket.replay_original`](../Examples/IndependentPacket.lean) with [scope and controls](research/language-programme/selection.md) |
| Transport a family of varying rows through two dependent binders | [`Wedge.run_reindex` and `Preserves.run_map_reindex`](../experiments/held-out-language/author/Trial.lean) use display maps and a pointwise law to recover every crossing. The family of rows is formed in Lean. | [Editable weaving proofs](../experiments/held-out-language/author/Replay.lean), [compiled parity interpretation](../experiments/held-out-language/Comparison.lean) and [held-out trial](research/language-programme/held-out.md) |
| Return every result under a finite dependent binder | [`Family.abstraction`, `curry_reindex` and `change_map`](../SquareKit/FirstOrderFamily.lean) abstract a semantic family over one display extension. Substitution needs a display map and reindexes the result at the lifted point. | [Varying payload](../Examples/ChoiceFamilies.lean) and [woven rows](research/language-programme/families.md) |
| Extend a first-order context with a finite dependent choice | [`Display`, `Map.lift_pair` and `Section.observe_weaken`](../SquareKit/FirstOrderDisplay.lean) use an executable bound over earlier slots and require maps to preserve admission. Lift by pairing and retain a selected value under an unused binder. | [Four stages](../Examples/GuardedChoices.lean), [`under_choice`, `independent_pairing` and `run_fields`](../Examples/ChoiceSubstitution.lean) and [experiment limits](research/language-programme/guarded-choices.md) |
| Combine an index binder and a new dependent packet selection | [`OpenPacket.Program`, `Program.replay` and `Program.eq_of_target_eq`](../Examples/OpenPacket.lean) retain a typed first-order tree. Equality of trees determines the selected meaning because both fields can be recovered. | [`Binder.letIndex_reindex`](../Examples/PacketBinder.lean), [`Variant.lastPacket_reindex`](../Examples/PacketVariant.lean) and [`Tree.assemble_subst`](../Examples/PacketInteraction.lean) in the [extension experiment](research/language-programme/interaction.md) |
| Replay named choices and recover the selected finite element | [`NamedChoices.admission` and `NamedChoices.selection`](../Examples/NamedChoices.lean) relate compiled expression traces to a derivation over dependent displays. This checks a concrete token list under the defined parser. | [Checked successes and rejections](../Examples/NamedChoices.lean) and [replay emitted by the CLI](research/language-programme/named-choices.md) |
| Prove one named selection legal for all supplied inputs | [`NamedChoices.uniform_iff`](../Examples/UniformChoices.lean) reduces compiled success to [`NamedChoices.requirements`](../Examples/ChoiceObligations.lean). `NamedChoices.reject_at` checks a failing legal input and its prefix. | [Two interacting choices, order under binding and restricted domains](../Examples/ChoiceCertificates.lean) and [certificate replay](research/language-programme/uniform.md) |
| Substitute open first-order terms under a let binder | [`Term.subst_comp`, `Sub.lift_pair` and `Sub.eval_substitution`](../SquareKit/FirstOrderContext.lean) compose typed substitutions on syntax, derive binder lifting from pairing, and act on environments for any primitive interpretation. | [`one_pass`, `lift_combinators` and `staged`](../Examples/FirstOrderContext.lean) and [capture and order controls](research/language-programme/contexts.md) |
| Declare judgments in telescopes and transport their instances | [`Contextual.localLaws`, `Contextual.interpret` and `Contextual.recover`](../SquareKit/DependentContextualAxioms.lean) generate typed instances of assumed rows. Interpretation needs structural rules, local substitution and closed row images. Recovery covers rows proved in the original theory. | [Native branch declarations](../Examples/NativeBit.lean), [their compiler](../Examples/NativeBitTranslation.lean) and [mixed projection](../Examples/NativeBitPacket.lean) |
| Lift a translation through additional nonbinding operations | [`TemplateMap.lifted_add`](../SquareKit/DependentTemplateExtension.lean) commutes with inclusion on old expressions for a template translation fixing the new symbols. Judgment preservation requires separate evidence. | [`NativeBit.old` and `NativeBit.compiler`](../Examples/NativeBitTranslation.lean) |
| Eliminate a derived rule with open premises | [`DoubleSubstitution.expansion` and `DoubleSubstitution.eliminate_graft`](../SquareKit/DependentDoubleSubstitution.lean) expand two typed substitutions by a branch theory map. Native erasure requires local admissibility and stability of the remaining assumptions. | [`DoubleSubstitutionClient.filled`, `DoubleSubstitutionClient.selected` and `DoubleSubstitutionClient.no_discharge`](../Examples/DoubleSubstitution.lean) and [scope](research/language-programme/elimination.md) |

## Maintenance and review

Before review, run `./check.sh --quick` from the repository
root in the development shell. It checks this index and its incoming links
from README, AGENTS and the completion guide without a build or network access.
The direct command is `python3 scripts/check-constructions.py`. Run
`./check.sh --tooling` when changing the checker.

For optional review hints, run `./check.sh --quick --since HEAD` before
committing, or substitute the task's base commit for `HEAD` to include commits.
This compares the base with the working tree. It lists current index links
to changed Lean files and new Lean paths, including nonignored untracked
files, experiments and rename destinations. Use a narrow base to reduce noise.
It cannot tell which declarations changed within a file, recover removed rows,
or decide whether a new construction belongs here. Review the diff too.
Hints alone do not cause failure. An invalid base or broken index does.

Keep one task per three-column row. Use inline relative links on one line,
simple Markdown headings for anchors and a local Lean client in the last
column. In each Lean link in the middle column, put the declaration names in
backticks as above. Qualify names enough to be unique within the linked file.
The checker scans conventional single-line public declaration heads, including
namespaces. It skips external URLs and does not resolve generated names, custom
syntax or unlinked prose. A spelling match cannot check a theorem's statement
or establish that a client still uses it.

Update this index in the same change that introduces or generalizes a
construction or proof usable by another client. Extend a matching row first.
Add a row when the task, required hypotheses or guarantee differs enough to
change a caller's choice. Keep private helpers and one-off applications out.
Link a focused research record for longer comparisons and label experiments.

- **Authors** give the task in caller vocabulary with common synonyms, link
  the defining Lean module, name the entry point, state the decisive inputs,
  result and limitation, and link a checked use. When moving, renaming,
  changing or removing an API or example, search here for the old path,
  declaration and task. Correct every affected row, replace retired examples
  and remove obsolete routes. Keep section links current.
- **Reviewers** start from the task without assuming the declaration name.
  Check whether a listed proof fits the proposed client and whether any
  separate proof needs different hypotheses or observations. Verify each
  affected route against the candidate's declarations and checked uses,
  including relative links and anchors. Flag missing reusable work, stale
  claims and broken paths during review. Leave unrelated rows alone.
