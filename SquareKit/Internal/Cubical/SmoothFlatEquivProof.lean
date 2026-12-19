import SquareKit.Internal.Cubical.SmoothEquivProjection
import SquareKit.Internal.Cubical.SmoothEquivAbstraction

/-! Apply the generic equivalence operation to a function paired with
its evidence. The second projection lies over exactly the mapped function. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax.PathCode.EquivInput.Abstraction
open CategoryTheory Limits IndexedTree Points StageFilling Flat EquivalenceSpace
universe u
variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt} {D : N.Decoder E}
    {Z : Leaf D} {K : Presheaf.Context.{u+1}} {A B : Ordinary.{u+1}}
    {p : A ⟶ δ K} {q : B ⟶ δ K} {s t : K ⟶ F.codes} {f : A ⟶ F.total} {g : B ⟶ F.total}
    {h : IsPullback f p F.family (delta s)} {k : IsPullback g q F.family (delta t)}
    {X Y : Ordinary.{u+1}} {r : X ⟶ δ ((total p q).obj here)}
    {b : Y ⟶ δ ((total p q).obj here)} {i : X ⟶ A} {j : Y ⟶ B}
    {l : IsPullback i r p (delta (equivBase p q))} {m : IsPullback j b q (delta (equivBase p q))}
    {G : EquivInput Z h k l m} (C : G.Abstraction)
    {L : Presheaf.Context.{u+1}} {σ : L ⟶ K} {U V : Ordinary.{u+1}} {a : U ⟶ δ L} {d : V ⟶ δ L}
    {α : U ⟶ A} {β : V ⟶ B} {c : U ⟶ V}
    (p₀ : IsPullback α a p (delta σ)) (q₀ : IsPullback β d q (delta σ))
    (o : c ≫ d = a) (P : ProofAt p₀ q₀ o)

theorem mapped_evidence :
    Represents (Flat.display p) (Flat.display q) (delta σ) (C.apply P.val)
      (Flat.display a) (Flat.display d) (mapped o) (Flat.change p₀) (Flat.change q₀) ∧
    ∃ (x : U ⟶ X) (y : V ⟶ Y) (u : IsPullback x a r (delta (P.val.app here)))
      (v : IsPullback y d b (delta (P.val.app here))) (S : VerticalInverse a d c)
      (T : VerticalInverse (Flat.display a) (Flat.display d) (mapped o)),
      x ≫ i = α ∧ y ≫ j = β ∧ G.inverse.Restricts S x y ∧
      G.image.Restricts T (Flat.change u) (Flat.change v) ∧ T.inv = mapped S.inv_over := by
  obtain ⟨x, y, u, v, S, T, w, e, z, b₀⟩ := C.at_map p₀ q₀ (ProofAt.represents p₀ q₀ o P)
  exact ⟨z, x, y, u, v, S, T, w, e, b₀⟩

def preserve : ProofAt (Flat.square p₀) (Flat.square q₀) (mapped_over o) :=
  Represents.snd _ _ (C.mapped_evidence p₀ q₀ o P).1

theorem preserve_pair : (C.preserve p₀ q₀ o P).val = C.apply P.val := rfl

variable {J : Presheaf.Context.{u+1}} {τ : J ⟶ L} {U' V' : Ordinary.{u+1}}
    {a' : U' ⟶ δ J} {d' : V' ⟶ δ J} {α' : U' ⟶ U} {β' : V' ⟶ V} {c' : U' ⟶ V'}
    (p₁ : IsPullback α' a' a (delta τ)) (q₁ : IsPullback β' d' d (delta τ))
    (o' : c' ≫ d' = a')

theorem preserve_pre (w : c' ≫ β' = α' ≫ c) :
    (C.preserve (composite p₁ p₀) (composite q₁ q₀) o' (ProofAt.pre p₀ q₀ o p₁ q₁ o' w P)).val =
      (ProofAt.pre (Flat.square p₀) (Flat.square q₀) (mapped_over o) (Flat.square p₁)
        (Flat.square q₁) (mapped_over o') (mapped_change p₁ q₁ o o' w) (C.preserve p₀ q₀ o P)).val :=
  C.pre P.val τ

end SquareKit.Cubical.SmoothModes.Crisp.Syntax.PathCode.EquivInput.Abstraction
