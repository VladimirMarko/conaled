# Smooth Flat, connected stages and higher descent

A change of site repairs the missing adjunction but loses a required
equalizer. Separating crisp and ordinary contexts avoids that adjunction.
It leaves another question. **Can a higher type built by taking the constant
sheaf in every cube degree be used directly in the cubical sheaf model?**
The answer is no for the nontrivial loop below, even with the maximal
covering sieve. This matters for the proposed identification of Flat with
the constant sheaf of the cubical global sections.

This is a paper investigation of [#832](https://github.com/VladimirMarko/conaled/issues/832).
The [design brief and independent assessments](myers-flat-contexts/brief.md)
record the sources and the two rounds of scrutiny. The [first attempt](myers-smooth-flat-lock.md)
concerned countable products. Here finite limits and the distinction between
two notions of descent are decisive.

## What the tests require

Use the [#801 source boundary](myers-smooth-modal-contract.md). I checked
the [checkpoint 759 digest](../history/myers/README.md) and inspected the
crisp modules. The selected-source incompatibility was accepted there.
The combined `WeilFlatPathIncompatibility` was still pending. Retain the
exclusions of RealFlat, the crystalline pullback assumption and the tiny
comparisons. The results below do not decide individual excluded axioms.

Take ordinary covering sieves, without hypercompletion. Distinguish two
uses of ordinary descent.

* In a diagram of set-valued sheaves every cube degree glues strictly
  matching sections.
* In the model of [Coquand, Ruch and Sattler (CRS), §§5.5–6](https://doi.org/10.1017/S0960129521000359)
  a type has uniform filling and an internal equivalence to its coherent
  descent data for each covering sieve. This includes the maximal sieve.
  Proposition 27 handles ordinary sheaves **constant in cubes**. Reversing
  the two directions of constancy would lose its hypothesis.

We test the second condition because the [reference request](../history/myers/conaled-requirements-2026-12-05.md#specific-proposed-modal-model-reference-deliverable)
calls for a cubical sheaf localization with the modal operations. The
first condition on its own remains useful. No identification of these
models or comparison with Schreiber's hypercompletion is assumed.

Use the existing [finite smooth presentations](../../SquareKit/SmoothPresentationCategory.lean)
with all opposite homomorphisms and the [open topology](../../SquareKit/SmoothOpenTopology.lean).
This includes stages without points and their empty covers. The two proper
opens x < 1 and x > −1 cover the line, with a common point forcing equal
constant labels. On disjoint components different labels glue. As before,
for c the cardinality of the continuum the site has at most c objects
and arrows. Use image families and sieves of cardinality at most c, with
at most 2^c choices per object.

For comparison take the full formal Cartesian stages in
[Schreiber, Definition 6.5.5](myers-modal-primary-sources.md). Code n real
coordinates and a finite real Weil algebra by a basis, unit, augmentation
and multiplication table satisfying its laws. Retain all maps in the
ambient opposite smooth algebras, including the coordinate x + ε on a
dual thickening. Use good open covers at fixed Weil algebra. Include a
strict initial empty stage with the empty cover. The same cardinal bounds
apply by finite generation and the finite Taylor description in nilpotent
directions. The [site comparison](myers-flat-contexts/alternatives.md)
explains the refinement by boxes. The arguments below only need the line,
the point, their displayed maps, point lifting on covers and the stated
constant labels.

## A right modality fails the equalizer test

Write B for De Morgan cubical sets and H for cubical diagrams of ordinary
sheaves. Let Δ take the associated constant sheaf cube by cube, Γ evaluate
at the smooth point, and F = ΔΓ. Constant sections on the line have a
single label in every degree. On the connected formal site this holds
on every nonempty stage, since the overlap graph of a good cover is
connected. The empty stage has a singleton. Taking the colimit of
sections over the opposite of the nonempty subcategory therefore defines
Π left adjoint to Δ, by the cocone property. Thus ΔΠ is left adjoint to
F there. On SmoothOpenSite the [product obstruction](myers-smooth-flat-lock.md)
precludes even this much.

Let Y be the sheafified line, constant in cubes. Its points a,b at zero
and one have initial equalizer. They differ on every stage with a point
and the empty cover forces a singleton elsewhere. Every map Y → F A takes
a and b to the same section by Yoneda and the single label calculation
at cube zero. Hence for **any** L left adjoint to F, precomposing by La
or Lb gives equal functions into every A, so La = Lb. Their equalizer
has domain L1. Preservation of the original equalizer would give L1 ≅ L0.
A left adjoint preserves the initial object and a left exact functor
preserves the terminal object. These differ already at the point.

This rules out the geometric morphism of [AKGB Definition 4.7](https://lmcs.episciences.org/14929/pdf#page=13)
with F on the right. It does not rule out the native constructor, whose
argument is crisp.

## Two zones and a test on the maximal sieve

The [foundations assessment](myers-flat-contexts/foundations.md) constructs
the different chain Δ ⊣ Γ ⊣ ∇. Here ∇K at U is a product of K over all
points of U. Both left actions are lex. For J ⊣ R the right operation on
a family over JX pulls its R-image back along X → RJX. Transpose over
the base using the triangles. Stability and the two composite comparisons
follow by testing the pullback projections. The two-zone calculation
takes a crisp K and an ordinary X over ΔK. For A over ΔK the new crisp
context is T = K ×_{ΓΔK} ΓA. Ordinary extension uses X ×_{ΔK} ΔT.
This gives the [source calculation](myers-flat-contexts/consumers.md)
for strict sheaves, including an endpoint comparison by cube shift.

Now work in the ambient cubical **presheaves** of CRS §4.2, with the
first, purely cubical face classifier. Regard ΔK here as the underlying
presheaf of the degreewise constant **sheaf**. Write D for CRS Definition
17 at the maximal sieve. A patch for B₀ is a smooth-natural cubical map
r : D B₀ → B₀ and a homotopy rη ∼ id. The inverse of an internal
equivalence supplies such a patch. It would have to work on the line
and on its points at once.

### A local input

Take a small fibrant cubical K with a based loop p unequal up to based
homotopy to the constant loop. For example use the cubical nerve of
the one-object group of order two. Label edges by group arrows with
composition on triangles of vertices. The nonidentity edge cannot bound
a square with the other three edges identities, by the two composites
across that square. The [native nerve](../../SquareKit/Internal/Cubical/GroupoidNerve.lean)
and [loop comparison](../../Examples/RestrictedGroupNerveComparison.lean)
supply local tests. The argument applies to **any** such K and needs
no identification of independently selected filling operations.

Take A = ∇K, with pointwise filling. This input is local. For a covering
sieve S at U, every point x belongs to S by point lifting. Send a descent
datum u to the tuple with x-component u(1)(x) evaluated at the identity
point. Restriction along g replaces x by gx, so this is natural even when
S varies by pullback. Cube substitutions commute, and the empty tuple is
unique. On η it returns the given tuple strictly. The left inverse gives
locality by the descent operation laws (CRS §§2.3, 5.2 and 5.5).
Evaluation ΓA recovers K. In particular the following failure occurs at
the proposed Flat of an actual local input.

### The path

Put B₀ = ΔK. At the line U, for every arrow g into U put b(g) equal to
one if g factors through its point 1 and zero otherwise. This external
case distinction chooses data at U. It need not commute with arbitrary
precomposition. For a chain of arrows f₀,…,fₙ ending at U in the order
f₀ : U₁ → U, f₁ : U₂ → U₁ and so on, let gₖ = f₀ ∘ ⋯ ∘ fₖ.
For (i₀,…,iₙ) in the CRS weight Pₙ, some iₖ is one. Define a path
Q in D B₀ at U by the following constant label on the final stage.

    Q(t)(i₀,…,iₙ)(f₀,…,fₙ) = p(t ∧ ⋁ { iₖ | b(gₖ) = 1 })

An empty join is zero. The formula commutes with cube substitution.
On iₖ = 0 for k < n the join forgets that term. Composing the adjacent
arrows deletes exactly that prefix. At k = n the same calculation uses
restriction of the earlier constant label along fₙ. These are all the
compatibilities of Definition 17. Smooth restriction of this datum
precomposes the first arrow of each chain with the test into U.

Along the point 1 all prefixes qualify. The join is one, so the
restricted path is ηp. Along 0 none qualify on stages with points.
Pointless final stages have a unique label section, so the restricted
path is η of the constant loop. These are equalities of entire paths.
There is no need for Q to close up at U.

If r existed, rQ would be a path of B₀ on the line. Its two point
restrictions must coincide since every cube there has a single label.
Naturality would make rη send p to the constant loop at the image
basepoint. A map homotopic to the identity acts on based loops by the
identity after change of basepoint along the homotopy. Conjugation
preserves the trivial loop, contradicting the choice of p. Thus B₀
cannot have even the maximal-sieve patch. The levelwise equivalence
of CRS Proposition 23 supplies no such natural inverse.

## Construction contract for #802

Use SmoothOpenSite and ordinary CRS sieve localization. Keep **raw contexts
and local types**. This is the change from the first assessments. The
[three addenda](myers-flat-contexts/brief.md#second-question) agree on the
failure above and identify a construction for the remaining test. The
following specifies the route and the lemmas to build. It does not certify
a finished instance.

### Raw actions and local right operations

Put P = presheaves on SmoothOpenSite's underlying category times the finite
De Morgan cube category. Write δ for smooth constant **presheaf**, including
at stages without points. Use the free category on two oppositely directed
generators as mode paths, with only identity 2-cells. Act on contexts by
δ : B → P and Γ : P → B. These are restrictions along projection and
insertion of the smooth point. Take their right adjoints Γ and ∇. In the
first case the smooth point is terminal, so a map out of δK is precisely
a family of sections at the point indexed by K. The unit identifies
K with ΓδK and the counit restricts the selected sections. In the second
case the unit evaluates at every point, and the counit evaluates at the
identity of the point. The triangles reduce to the identity restriction
and successive restriction. Compose adjunctions along words. For each
use the slice construction above. The comparison after a base change
is identity on the base coordinate and uses the right functor's pullback
comparison on the other coordinate. Hence identity and composition hold
by projections, including for a composite word.

Use the cube interval and CCHM faces pulled from B, the first choice in
CRS §4.2. Both left actions preserve finite limits by evaluation. Adding
one coordinate computes interval exponentiation by Yoneda. Its external
right adjoint is right Kan extension along the shift. Both actions leave
cube terms, endpoint equations, faces and the fresh-coordinate universal
quantifier unchanged, also along words. This is the restriction/right Kan
case of [AKGB 4.11 and 4.15](https://lmcs.episciences.org/14929/pdf#page=15).
Choose the two site functors on the generators and their strict composites.
No left Kan exactness premise arises. Fill Γ by evaluation at the point,
∇ componentwise on points and δ by applying the same cubical operation at
each stage. In slices take the indicated fibers. Restrictions reindex
the components, so the boundary and uniformity laws reduce to those of
the input. This constructs the raw operations required by AKGB 4.10.

Γ lands in B without a smooth locality test. For Z over ΓX the dependent
codiscrete image over X has at ρ the product of Z at all point restrictions
of ρ. The earlier retraction applies in each such fiber, under arbitrary
substitution. Thus **the right operations** restrict to local types.
A context extension in P may use a nonlocal domain. Do not install δ as
an operation taking arbitrary types to local ones.

### Build the local replacement, including computation

For a raw filled family T over W, construct L T with unit i over W.
The following adapts [CRS §6, Lemma 29 and Appendix B](https://doi.org/10.1017/S0960129521000359).
Their displayed tree construction treats natural numbers. The new work
is the parameterized version and its interaction with the two modes.

1. At a generalized w form well-founded trees with leaves i(a) for
   a in T(w), homogeneous composition, and patch and left-inverse path
   nodes for every covering sieve S. A patch consumes Dₛ-data in trees.
   Its branches range over cube substitutions, weights and finite
   composable chains whose first arrow belongs to S. After that arrow
   the pulled-back sieve is maximal. Use the good-element equations of
   Appendix B for the cubical substitutions, zero weights, matching tube
   and cap. Restrict w and the leaf, pull back S and precompose the first
   arrow. At the zero endpoint of the inverse path return patch of η of
   the restricted child. At one return that child. When a tube becomes
   total return its specified top. These special reductions commute with
   further restriction by the matching equations. In particular the
   zero endpoint after mixed restriction uses precisely naturality of η.
   Reindexing a parameter uses the same trees over its restrictions.
2. A map of the leaf families over all restrictions gives a map by
   relabeling. On a patch use it on every branch at the restricted
   parameter. On inverse paths and compositions keep the constructor
   unless a boundary reduction applies. Naturality of η and the tube
   equations give the same answer across these reductions. Induction
   on the children gives strict preservation of identity and composition.
   Consequently transport of T on a line constant on a face relabels
   trees by identity on that face. This is exactly the transport premise
   in [Coquand, Huber and Mörtberg, Definition 3 and Lemmas 4–5](https://arxiv.org/pdf/1802.01170#page=4).
   Combine with homogeneous composition to get dependent composition.
   The connection formula fills by composing along the line cut off
   at the current coordinate, adding its zero face with the original
   cap. At one this is the original composition and on a full face
   it returns the tube. Check both orientations by interval reversal.
3. The patch nodes and their paths give locality. For any local dependent
   motive, CRS Lemma 29 supplies dependent patch data for each S over
   these very operations. Recurse on the tree, using the given branch
   at i, dependent patch and path data on their nodes, and dependent
   composition over the homogeneous filling on a composition node.
   At a newly total face the filling is the tube, so the section agrees
   with the restricted top. The leaf computes strictly. Uniqueness up to
   path follows by the same induction into the path family between two
   sections. This path motive is local for each S separately by left
   exactness of Dₛ (CRS §§2.3 and 5.5), independently of the argument
   for simultaneous reflection below. In particular restriction along i is an equivalence on
   section types for local motives, even in larger levels.

### Levels and left exactness

Work externally with a strictly increasing sequence of strongly inaccessible
bounds κℓ above 2^c, the countable cube syntax and the selected site codes.
These are paper size assumptions. No inaccessible-cardinal axiom is added
to Lean. At every level classify filled families with fibers below that
bound over arbitrary contexts, using the cubical presheaf universes in
CRS §4.2. Choose the subuniverse of simultaneous-local types. A displayed small fibration
has strictly bounded fibers and an actual decoding pullback. Internal
smallness of homotopy fibers only gives small representatives up to
equivalence.

* Evaluation, restriction, right Kan limits over the cube shift and the
  dependent point products use fewer than κℓ entries. For fixed descent
  data in a base, a lift through a small family is a compatible tuple of
  lifts along the small set of chains, weights and cube substitutions.
  Products and the subset of compatible choices are small irrespective
  of base size. This applies to displayed Dₛ and its action on maps.
  Intersections refine any pair of covering sieves and the maximal one
  exists. CRS §§3.2 and 5.5 therefore give locality of the simultaneous
  universe at the next level.
* For a fixed generalized parameter, all labels over all its restrictions
  and the arities of the constructors have a common bound below κℓ.
  Take a regular cardinal strictly between that bound and κℓ. Tree ranks
  are less than this regular cardinal by well-founded induction. The
  stages of the tree construction remain small by regularity and strong
  limit of κℓ. The good subset is small. Using identical trees in the
  next universe and elimination into larger local motives identifies
  the two reflections on small inputs. Thus connectedness (contractibility
  after reflection) agrees at both levels and so does locality, as required
  by CRS Definition 35. Closure under sums follows for each sieve by
  Proposition 7. The reflection with dependent elimination is a modality.
* For a map with strictly small pointwise fibers, relabeling trees also
  has strictly small pointwise fibers. At a fixed output tree, relabeling
  preserves constructor shape since the reductions depend on faces and
  endpoints alone. There are fewer than κℓ leaf positions by regularity
  and the arity bounds, even for a large codomain. Lifts form a subset
  of the product of the corresponding input fibers, subject to matching.
  This count gives no filling operation on the map.
* Apply Proposition 36(2) for homotopy left exactness and internal
  smallness of homotopy fibers at the next level. For f with a small
  displayed family over X, reflect each fiber and extend the resulting
  code into the local universe along X → LX. Decode that extension over
  LX for the chosen small fibration. The connected/modal factorization
  argument in the proposition compares its total space over LX with
  L of the original total space by equivalence. Retain this comparison
  under substitution by doing the construction on generic parameters.
  Indeed, over a stage with empty covering sieve, L∅ → L1 hits the
  empty patch of η of a leaf but cannot lift the inverse path from
  that patch to the leaf. No leaf has a preimage. Thus literal Lf
  need not even be a fibration.
* Use ordinary cubical Π into local fibers, including over raw domains.
  For a modality these products are local by dependent elimination
  pointwise and function extensionality. Path families of local types
  are local by left exactness. Form equivalences with their full fiber
  contractions. Classify on generic parameters and reindex the resulting
  code and decoding square. Preserve explicit lifts and both directions
  of their decoding comparisons under composition. The rule spaces for
  crisp induction, its computation and E use ℓ+1. The ordinary source
  Code and Truth remain at ℓ+1 and ℓ+2, respectively. Neither Γ of the
  P-universe nor the B-universe is identified with the other.

### Scope of the descended adjunctions

For a local target A, maps LδK → A correspond **up to equivalence** to
maps δK → A by the leaf rule, hence to maps K → ΓA by raw adjunction.
Use the extension of raw evaluation for the counit and Γi following the
raw unit for the unit. One triangle reduces on leaves and extends by
tree induction into paths, the other computes by the leaf rule.
The same argument uses sections in slices. Raw substitution and the
two raw adjunctions retain their strict laws. Literal bijections of all
local maps would be a different demand.

There is a separator even for a replacement other than these trees.
Suppose J were a left adjoint to Γ from B into the full ordinary category
of CRS-local filled types with all underlying natural maps. For any
site/cube object d the right adjoint to evaluation at d on P sends the
two-element set to Z with Z(e) the functions from Hom(d,e) to two labels.
This is injective against every monomorphism. Extend the datum under the
adjunction, a function on the smaller set at d, by a default value.
It has uniform fillings by extending once over the mono of the generic
open box into its whole cylinder and pulling back. The same extension
with prescribed endpoints contracts it to its default point. It is
therefore local for every Dₛ, since these operations preserve contractible
types. For any fibrant K the adjunct of the unit gives δK → JK. Its
precomposition into every such Z must be bijective by the two adjunctions.
Thus precomposition on all two-valued functions at each d is bijective,
forcing δK → JK to be an isomorphism there. But raw δ of two discrete
points fails the empty-cover condition. Its two values at the empty
stage cannot be equivalent to the singleton of empty descent data.
This excludes that strict local adjunction. The raw context presentation
avoids it.

## Source-to-model obligations

Here is the selected fragment. The strict computations are the displayed
substitution, function, projection and constructor rules used by the
four checkpoint modules and their shared dependency `Crisp.agda` below. Do not extrapolate to every generated
Agda conversion or to a general importer.

| Judgment or client | Construction and acceptance test |
|---|---|
| Two zones | Use a cubical K and X over δK. Substitutions are k and a map over δk. For local A over δK let T be its Γ-family over K. A crisp variable extends K by T and pulls X back along δ of that projection. Its ordinary value is the counit. A crisp argument requires a section over K. Reject boxing a free ordinary variable, even if its semantic type is discrete. |
| Crisp function type | Curry along the raw pulled-back extension, including ordinary parameters in the body. Apply only to legal crisp arguments. Check the diagonal substitution y := x and successive nonidentity substitutions on generic codes. |
| `Crisp.agda` | Flat A is L(δT) over δK, weakened to X. Box uses i on the transposed argument. A branch of ordinary dependent elimination is a section on the raw extension. Local induction extends it with strict computation at box. Derive counit, map, duplicate, both duplicate counits, functor laws, naturality and coassociativity by this rule and elimination into paths. Test the nested matches of Code and Family, including their universe-valued motives. |
| `CrispFlat.agda` | The next paragraph gives separate crisp induction and propositional computation for the chosen inducer. Test the varying motive `duplicate u ≡ box u`, the box computation path, ordinary outer elimination for `duplicate-counit` and both idempotence recoveries. |
| Cubical Path | For every admitted crisp A,x,y the raw shift identifies δΓ of the path fiber with the path fiber of δΓ. Apply L and use its homotopy pullback comparison for identity types. This gives E with forward map extending application of i to a path. Build its inverse and both homotopies from the comparison equivalence, including endpoint substitution. On a leaf, reflexivity and counit follow by the computation of i and evaluation. Extend counit compatibility by local induction. |
| `CrispIdentityFromFlatPaths.agda` and `CrispFlatPathCoherence.agda` | Abstract E over the generic crisp parameters of the local universe in P and endpoints. Feed this crisp rule to the existing construction. Recenter the contraction at the boxed reflexivity witness, retain propositional β, then run the `CrispIdentity.agda` comparison with its two recoveries, reflexivity, counit, naturality and actual action on equivalences. No equality with the initial E is required. |
| Ordinary clients | Retain [ordinary inductive identity and J](../../SquareKit/Internal/DependentJudgments/SheafModel.lean) separately. No identification with Cubical Path is used. Include [the direct affine KL isomorphism](../../SquareKit/SmoothOpenKL.lean) with inverse and derivative. Cube-constant sheaves are local by CRS Proposition 27. Their exponentials are cube-constant since maps from a representable cube to a constant set are constant. In the smooth direction the presheaf exponential of sheaves is a sheaf by gluing maps locally. Compare both evaluation and currying. |

For crisp induction put V = ΓLδT over K and j = Γi. For any filled Z over
V, form its dependent codiscrete image over LδT. A section over j
transposes to the branch over δT. Extend by local induction and transpose
back. This extends sections with strict computation on j. First use the
constant-in-V family T pulled back from K and the identity branch to get
q with qj = id. Next use the path family from jq to identity with the
reflexivity branch to get a homotopy relative to j. For a varying motive
over δV transport the datum at qv along this homotopy after δ. On j
the transport is along reflexivity, giving the separate propositional β
by transport along a constant line. This construction is over the generic
parameters, including the motive and datum. It requires no arbitrary
choice of an inverse at each closed input.

For the higher control take A = ∇K for the group nerve above. Box the
generator path using E's forward comparison on its leaf. A based null
homotopy would evaluate by Γ and q to one of the generator, since qj is
identity. Check both recovery paths on this example. No crystalline,
all-Weil or full KockField clause is admitted. For #748 retain its original
site but require comparison of the exact internal nontriviality, negated
simultaneous zero and truncated local existence clauses. The ordinary
exponential argument supplies no such truncation comparison.

## Decision and order of work

Select the raw two-zone and free local replacement contract for construction.
The two rejected interpretations have explicit counterexamples. The repaired
route uses the underlying presheaf cosmos for strict context laws and the
local type interpretation for descent. Its use of homotopy after localization
is essential. No strict local Hom adjunction is selected. The test for #802
is to build these operations and their coherence, including the following
dependencies in order.

1. Instantiate the site, both raw restrictions, right adjoints and displayed
   products. Verify the point retraction, the empty and overlapping covers
   and the mixed coordinate x + ε. Keep the direct scalar client.
2. Construct the indexed good trees. Test a pulled-back patch branch and a
   cube substitution taking an inverse path to its patch endpoint. Check
   transport fixed on a face and a tube becoming total. Establish dependent
   elimination with strict leaf computation, also into a larger local family.
   Failure here would affect both ordinary elimination and the proof for j.
3. Build the generic small families, code comparisons and lift coherence.
   Verify the preceding lex comparison, the two relative extensions for j,
   the actual E and the group-nerve control. Keep the selected fillers.
4. Only then can #803 finish the source fundamental theorem. Check the
   source judgments and computations above on the pinned declarations.
   No syntax translation, new Lean proof, Agda acceptance or realization
   of #806 R4 and #807 is claimed by this paper contract.
