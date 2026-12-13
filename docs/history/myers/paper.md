# Reading the Myers formalization against the paper

Use the number from [Myers, arXiv:2205.15887v1](https://arxiv.org/html/2205.15887v1)
as a key in `math/paper-map.json` inside the [reference archive](README.md).
Read `scoped_correspondence` and the enclosing Agda module parameters alongside
each declaration. Module names below are relative to `src/Orbifolds/`.
The map records the external project's judgments. Its issue IDs belong to
that project.

## What the index covers

For this archive we matched the map against the v1 HTML. The 199 numbered
theorem environments (all `div.ltx_theorem` except the acknowledgements)
match by fragment identifier, number and kind. All 218 entries in the
`declarations` lists point to files containing the final component of the
cited name. The checkpoint records all 110 such files as accepted. This
checks navigation and recorded status. Text matches cannot resolve qualified
names, establish that a proof uses the intended hypotheses or validate every
correspondence.

The external project classified 100 named results (42 lemmas, 26 theorems,
22 propositions and 10 corollaries) as follows.

| Rows | Interpretation | Where to start |
|---:|---|---|
| 39 | Positive correspondence at the stated scope | Lemma 2.3.2, `Quotients.FamilyAction.quotient-identifications`, keeps a group element and a path witnessing its action. A set quotient would lose this information. |
| 58 | Relative correspondence, requiring attention to the chosen presentation or premises | Theorem 6.3.7 below |
| 3 | A corrected result and a refutation of the printed reading | E01–E03 below |

The other 99 entries comprise 45 definitions, five axioms, 26 remarks,
15 examples, seven warnings and one informal definition.

The 49 entries with a `nonresult_review` include the remarks, examples,
informal definition, five warnings and two of the definitions. Warnings
6.2.3 and 6.2.20 instead have `compactness_interfaces`. Of the 49, the project
identified nine narrative items, seven covered by named results, 31 with
a remaining assertion or comparison and two missing concrete definitions.
For the latter, generic subgroup or atlas machinery leaves open the
Hermitian cycles of Definition 2.2.10 and the specified finite orthogonal
charts of Definition 5.3.2. Counting indexed entries as completed proofs
would obscure these gaps.

## Corrections that affect reuse

We compared the following v1 passages with the indicated source declarations.
The identifiers follow `math/corrections.md`. These checks concern the
statements and selected proof steps. Consider the
assumptions of each result separately. In the crisp Kock-field and
identity-induction context, `WeilFullPostulateIncompatibility.Context.incompatible`
derives a contradiction from strict order, crystalline preservation of
crisp pullbacks, RealFlat, general Kock–Lawvere and all-Weil tininess
together. See the [comparison of assumptions](../../research/myers-smooth-modal-contract.md)
before combining results.

- **E01 · [Lemma 2.2.12](https://arxiv.org/html/2205.15887v1#S2.SS2.Thmthm12).**
  Fix carrier transport by a loop to be the action of `g`. To test
  membership in the transported subset at a target point, transport that
  point **back** first. See `SubgroupTorsors.Subgroup.transport-membership`. On three
  points with the cyclic shift, the singleton at zero moves to one. The
  printed precomposition puts it at two. This is the closed example
  `PredicateTransportCounterexample.RegularC3Action.subtorsors-differ`.
  The error concerns the transport formula, leaving the subgroup construction
  available with the corrected formula.
- **E02 · [Proposition 6.1.7](https://arxiv.org/html/2205.15887v1#S6.SS1.Thmthm7).**
  Giving every natural number the same label satisfies the printed
  uniqueness condition. See `AssociationCounterexample.printed-criterion-is-false`.
  Require instead that each point have some label and each label identify
  at most one point. The graph then embeds into the labels and surjects
  onto the points. `Association.bounded-association-characterization`
  preserves the specific finite bound and uses propositional truncation
  for existence. `composeAssociation` shows that corrected relations compose.
- **E03 · [Proposition 6.2.4](https://arxiv.org/html/2205.15887v1#S6.SS2.Thmthm4).**
  A singleton predicate can forget the paths in a homotopy fiber.
  `ProperMaps.compactFibers→Proper` works for arbitrary codomains.
  `proper≃CompactFibers` and `pullbackProper` assume a set codomain.
  In `HigherPropernessCounterexample.Ring`, the point of the additive
  real group's torsor delooping is subtype-proper, yet its fiber at
  that point recovers the noncompact real line. Its self-pullback fails
  properness. This argument assumes a Kock field, strict order, ordered
  ring compatibility and the interval-ball covering property. It gives a
  conditional internal counterexample. The [external properness comparison](../../research/myers-properness-comparison.md)
  concerns a separate obstruction.
- **E04 · [Before Definition 3.2.1](https://arxiv.org/html/2205.15887v1#S3.SS2.Thmthm1).**
  Nullifying the circle forces sethood. To allow nontrivial loops in
  discrete groupoids, `ShapeOne` nullifies the real line and the lifted
  2-sphere. Compare `SphereNullification.At.null-truncated` at indices
  one and two with `ShapeOne.Ring.modal-characterization`, which identifies
  the resulting modal types with shape-modal groupoids. This changes a
  definition and falls outside the three corrected result rows.

The register also reports editorial issues E05–E08. Normalize a Hermitian
basis vector by its norm (2.1.7). Use positive denominators and test both
signs in a reciprocal bound (4.2.5). Make inhabitance explicit before
selecting a cycle element (2.2.10). Read the tangent construction as giving
a module (4.2.19). These repairs alone supply neither a Hermitian classifier
nor a proof that the revised bounds characterize infinitesimals.

## What the positive results buy

**[Theorem 4.2.19](https://arxiv.org/html/2205.15887v1#S4.SS2.Thmthm19).**
`HigherTangentModules.Ring.tangent-module` uses infinitesimal linearity
without requiring the space to be a set. It exhibits a product-preserving
diagram by restricting a pointed mapping construction to finite free
module tests. `tangent-module-identification` recovers the actual tangent
fiber in rank one. This is a concrete presentation of the higher module.
It leaves classification of arbitrary coherent modules open.

**[Corollary 5.2.12](https://arxiv.org/html/2205.15887v1#S5.SS2.Thmthm12).**
In `PenonInverseFunctionTheorem.Ring.Map`, fix the Kock-field and
Kock–Lawvere inputs and the two Penon manifolds.
The implication from crystalline étaleness to the tangent pullback
uses no infinitesimal inverse-function premise. The reverse implication
takes it explicitly. The equivalence cannot be used to discharge that
premise.

**[Theorem 6.3.7](https://arxiv.org/html/2205.15887v1#S6.SS3.Thmthm7).**
Start at `FullProperEtaleOrbifolds.Context.Presentation.Ordinary.proper-etale-completion-orbifold`.
The conclusion concerns the completed object type with the full
infinitesimal tests. The object manifold supplies sethood in
`ProperEtaleManifoldOrbifolds`. Consequently
`GroupoidGeometry.ArrowSpace.properSourceTarget→CompactHoms` can apply E03 at a
product of sets. The principal application survives the correction.
The inputs still include internal Dubuc–Penon properness of the source-target
map, crystalline étaleness of the source, manifold structures, analytic
hypotheses, tininess and crisp rules including Flat/truncation distribution
at two levels. Applying this theorem to a classical presentation requires
evidence for those inputs.

**[Theorem 6.4.1](https://arxiv.org/html/2205.15887v1#S6.SS4.Thmthm1).**
`CrispQuotients.Context.FiniteProof.Action.finite-group-quotient-orbifold`
takes a microlinear set acted on through a crisp delooping with finite
loop group. The identity type from Lemma 2.3.2 embeds into that finite
group because the equality in the acted-on set is propositional. The
construction derives quotient microlinearity separately, using the
Kock field and crisp preservation assumptions. Check the test family
in `Orb` before comparing this result with the full-test conclusion of
Theorem 6.3.7.
