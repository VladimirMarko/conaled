import Examples.SmoothNamedCoherence
import SquareKit.Internal.Cubical.SmoothEquivInput

/-! Map the generic crisp equivalence once. Supply a section and then
change the context, retaining its represented function and both laws. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothEquivInput
open CategoryTheory Limits SquareKit.Cubical.SmoothModes Crisp Crisp.Syntax
  IndexedTree Points StageFilling Vertical Mixed Flat Decoding PathCode SmoothOpenCode
universe u
variable {K : SquareKit.Cubical.Presheaf.Context.{u+1}} {A B : Ordinary.{u+1}}
    {p : A ⟶ δ K} {q : B ⟶ δ K}

theorem actual {s t : K ⟶ flatCodes.{u}.codes} {f : A ⟶ flatCodes.{u}.total}
    {g : B ⟶ flatCodes.{u}.total}
    (h : IsPullback f p flatCodes.family (delta s)) (k : IsPullback g q flatCodes.family (delta t)) :
    ∃ (N : PathCode flatCodes.{u}) (E : N.InductionAt) (D : N.Decoder E) (Z : Leaf D),
      N.Induces Types.own E ∧
      Nonempty (EquivInput Z h k (IsPullback.of_hasPullback p (delta (equivBase p q)))
        (IsPullback.of_hasPullback q (delta (equivBase p q)))) := by
  obtain ⟨N, E, D, _, H, ⟨Z⟩⟩ := SmoothNamedCoherence.actual.{u}
  exact ⟨N, E, D, Z, H, equiv_input Z h k _ _⟩

variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt} {D : N.Decoder E}
    {Z : Leaf D} {s t : K ⟶ F.codes} {f : A ⟶ F.total} {g : B ⟶ F.total}
    {h : IsPullback f p F.family (delta s)} {k : IsPullback g q F.family (delta t)}
    {X Y : Ordinary.{u+1}} {r : X ⟶ δ ((EquivalenceSpace.total p q).obj here)}
    {b : Y ⟶ δ ((EquivalenceSpace.total p q).obj here)} {i : X ⟶ A} {j : Y ⟶ B}
    {l : IsPullback i r p (delta (equivBase p q))} {m : IsPullback j b q (delta (equivBase p q))}
    (G : EquivInput Z h k l m) {z : δ K ⟶ EquivalenceSpace.total p q} {e : A ⟶ B}
    (o : EquivalenceSpace.Represents p q (𝟙 _) z p q e (𝟙 _) (𝟙 _))
    {L : SquareKit.Cubical.Presheaf.Context.{u+1}} {σ : L ⟶ K}
    {U V : Ordinary.{u+1}} {a : U ⟶ δ L} {d : V ⟶ δ L}
    {α : U ⟶ A} {β : V ⟶ B} {c : U ⟶ V}
    (p₀ : IsPullback α a p (delta σ)) (q₀ : IsPullback β d q (delta σ))
    (over : c ≫ d = a) (w : c ≫ β = α ≫ e)

include o p₀ q₀ over w in
theorem section_change :
    let u := delta σ ≫ z
    ∃ (x : U ⟶ X) (y : V ⟶ Y) (u₀ : IsPullback x a r (delta (u.app here)))
      (v₀ : IsPullback y d b (delta (u.app here))) (S : VerticalInverse a d c)
      (T : VerticalInverse (Flat.display a) (Flat.display d) (mapped S.over)),
      x ≫ i = α ∧ y ≫ j = β ∧
      EquivalenceSpace.Represents (Flat.display r) (Flat.display b) (delta (u.app here))
        (delta σ ≫ delta (z.app here) ≫ G.term) (Flat.display a) (Flat.display d) (mapped S.over)
        (Flat.change u₀) (Flat.change v₀) ∧
      G.inverse.Restricts S x y ∧ T.inv = mapped S.inv_over ∧
      T.left.post (Flat.change u₀) = G.image.left.reindex (Flat.change u₀) ∧
      T.right.post (Flat.change v₀) = G.image.right.reindex (Flat.change v₀) := by
  intro u
  obtain ⟨x, y, u₀, v₀, S, T, i₀, j₀, r₀, h₀, h₁, b₀⟩ := G.at_map p₀ q₀ (o.pre p₀ q₀ over w)
  exact ⟨x, y, u₀, v₀, S, T, i₀, j₀, r₀, h₀, b₀, h₁.left, h₁.right⟩

end Examples.SmoothEquivInput
