# Two ways of realizing a biprincipal action

The [finite refinement test](higher-refinement.md) starts with strict
inverses on individual opens. Here is a different sufficient condition
for higher Morita invariance. It requires coherent actions and principal
anchors. There is no choice of local inverse functors.

## A theorem in an ∞-topos

This section is a mathematical argument outside Lean. Use homotopy
pullbacks throughout. We use universality of colimits, effectivity of
groupoid objects and Čech descent for effective epimorphisms as in
[Lurie, Higher Topos Theory, §§6.1–6.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=553).
For the principal action condition compare
[Nikolaus, Schreiber and Stevenson, §3](https://arxiv.org/pdf/1207.0248#page=20).

Let G and H be groupoid objects. Let P have anchors l to G₀ and r to
H₀. A coherent commuting action here means a bisimplicial action nerve
B with the two compatible augmentations, to G in the H direction and
to H in the G direction. Its entries are

    B(m,n) ≃ Gₘ ×_{G₀} P ×_{H₀} Hₙ.

Choose the vertices incident with P. Each row is the base change of
the right action nerve along that vertex of Gₘ, and likewise for
columns. This specifies the simplicial identifications, including
the outer faces which move P. A list of degreewise equivalences or a
commuting square in the homotopy category would be insufficient.

Suppose both anchors are effective epimorphisms and both shear maps

    P ×_{H₀} H₁ → P ×_{G₀} P,     (p,h) ↦ (p,ph)
    G₁ ×_{G₀} P → P ×_{H₀} P,     (g,p) ↦ (gp,p)

are equivalences. Then the two quotient objects |G| and |H| are
equivalent, naturally for maps of these data.

Indeed the augmented right action nerve maps canonically to the Čech
nerve of l by its vertices. These are groupoid objects and this map
is an equivalence in degrees zero and one by the shear condition.
The Segal maps now make it an equivalence in every degree. Base change
shows that row m realizes to Gₘ, since the pulled back anchor is still
an effective epimorphism. These equivalences are the maps induced by
the augmentation itself, hence compatible with every G operator.
The second shear and r give the column assertion. Thus

    |G| ← colim_{m,n} B(m,n) → |H|

has both legs invertible. To see why the single colimit works, mapping
it into any Z gives the limit of mapping spaces over the product
index. Taking the two limits successively in either order represents
that same space of coherent cones. Compose the inverse of the left leg
with the right. Reversing them gives its inverse. Precomposition
therefore gives an equivalence of mapping spaces into every Z,
including all higher homotopies. For a map of such diagrams the two
squares with the augmentations commute, which gives naturality.

One side alone would allow the right principal H-bundle H over the
point with the trivial group on the left. For a nontrivial discrete
group H in spaces the left shear is the diagonal H → H × H and
the quotients are the point and BH, distinguished by their loop spaces.

## Composition

For a second biprincipal H–K object Q, form the three-direction action
nerve with degrees Gₘ, P, Hₙ, Q, Kᵣ joined at adjacent anchors. The H
bar faces act on P and Q at the two ends. Assume coherent multi-actions,
so these assemble into the indicated diagram. Its middle realization
is the nerve for the balanced product by universality of colimits.
Realizing the K direction first removes Q by the preceding Čech
argument, leaving the G–P–H diagram. Realizing G first similarly
removes P. The two maps to |H| agree coherently since both use the
same projection onto the H strings. The maps to |G| and |K| factor
through the corresponding projections of the balanced nerve. Thus the
comparison for the product agrees with the composite, by cancellation
of equivalences. Equivalently, after pulling the product back along
P → G₀ it becomes P ×_{H₀} Q, by the right shear of P and the split
bar resolution of Q (insert an identity at the free H end). This
checks right principality locally. The other shear gives the symmetric
check. The regular bibundle gives the identity by the same split
resolution, or by the natural transformation joining the two vertex
projections by the distinguished arrow. This argument compares the
specified composites. Constructing an entire higher category of
bibundles and a coherent localization functor is a further task.

## What survives prolongation?

In space-valued sheaves on the smooth open site, exponentiation by D
preserves pullbacks. It also preserves effective epimorphisms here.
Indeed a section of the prolonged target at A is a section at the dual
stage, by Yoneda and the represented product. The original map
admits local lifts there up to paths, by local surjectivity on components.
Take the sieve of arrows admitting such lifts. The
[parameter cover lemma](../../SquareKit/SmoothDualCover.lean) gives a
cover of A by arrows whose duals lie in that sieve. This supplies
the required local lifts of the prolonged section. The test is on
components only for effective epimorphy. The shear tests still require
equivalences of spaces.

Consequently the prolonged action again satisfies the hypotheses.
Moreover G is the Čech nerve of G₀ → |G| by effectivity. Applying the
two preservation results shows |Gᴰ| ≃ |G|ᴰ via the canonical map.
The same reasoning on the rows and columns compares the prolonged
span with the span of prolonged actions. This uses no assertion that
exponentiation preserves arbitrary colimits. It supplies no tangent
addition on a general quotient.

## Checked scope

[Lean](../../SquareKit/DoubleDescent.lean) proves the ordinary categorical
comparison for two diagrams of colimiting cocones on a functor and its
flip, each with a specified outer colimit. It uses Mathlib's
`DiagramOfCocones` and keeps the actual legs. Descending the opposite
legs first along each row and then along the outer cocone gives the
comparison. Agreement on double legs proves both inverse identities
and the naturality square for compatible maps, without global colimit
instances. The [example](../../Examples/DoubleDescent.lean) uses two
commuting translations of a commutative group on G × X. Each order
leaves X and respects every parameter map. Collapsing the same labels
under a trivial action fails the row test. This ordinary example
cannot detect the loop space of BH.

A separate checked lemma transports local surjectivity of Type-valued
presheaves through dual precomposition twice. The argument about
space-valued sheaves above remains external. These proofs do not
implement untruncated stackification, prove a comparison with every
normalized higher diagram, or turn a general bibundle into smooth
manifold data.
