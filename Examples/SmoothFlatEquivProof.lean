import SquareKit.Internal.Cubical.SmoothFlatEquivProof

/-! Start with evidence over a supplied function. Check the original
equivalence application, its projected map and both mapped recoveries. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothFlatEquivProof
open SquareKit.Cubical.SmoothModes Crisp Crisp.Syntax PathCode
open CategoryTheory Limits IndexedTree Points StageFilling Flat EquivalenceSpace
universe u
variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt} {D : N.Decoder E}
    {Z : Leaf D} {K : SquareKit.Cubical.Presheaf.Context.{u+1}} {A B : Ordinary.{u+1}}
    {p : A ⟶ δ K} {q : B ⟶ δ K} {s t : K ⟶ F.codes} {f : A ⟶ F.total} {g : B ⟶ F.total}
    {h : IsPullback f p F.family (delta s)} {k : IsPullback g q F.family (delta t)}
    {X Y : Ordinary.{u+1}} {r : X ⟶ δ ((total p q).obj here)}
    {b : Y ⟶ δ ((total p q).obj here)} {i : X ⟶ A} {j : Y ⟶ B}
    {l : IsPullback i r p (delta (equivBase p q))} {m : IsPullback j b q (delta (equivBase p q))}
    {G : EquivInput Z h k l m} (C : G.Abstraction)
    {L : SquareKit.Cubical.Presheaf.Context.{u+1}} {σ : L ⟶ K} {U V : Ordinary.{u+1}} {a : U ⟶ δ L} {d : V ⟶ δ L}
    {α : U ⟶ A} {β : V ⟶ B} {c : U ⟶ V}
    (p₀ : IsPullback α a p (delta σ)) (q₀ : IsPullback β d q (delta σ))
    (o : c ≫ d = a) (P : ProofAt p₀ q₀ o)

theorem project :
    let R := C.preserve p₀ q₀ o P
    R.val = C.apply P.val ∧
    R.val ≫ EquivalenceSpace.forget (Flat.display p) (Flat.display q) =
      EquivalenceSpace.transpose (Flat.square p₀) (Flat.square q₀) (mapped_over o) ∧
    ∃ (x : U ⟶ X) (y : V ⟶ Y) (u : IsPullback x a r (delta (P.val.app here)))
      (v : IsPullback y d b (delta (P.val.app here))) (S : VerticalInverse a d c)
      (T : VerticalInverse (Flat.display a) (Flat.display d) (mapped o)),
      G.inverse.Restricts S x y ∧ T.inv = mapped S.inv_over ∧
      T.left.post (Flat.change u) = G.image.left.reindex (Flat.change u) ∧
      T.right.post (Flat.change v) = G.image.right.reindex (Flat.change v) := by
  intro R
  obtain ⟨x, y, u, v, S, T, _, _, h₀, h₁, e⟩ := (C.mapped_evidence p₀ q₀ o P).2
  exact ⟨C.preserve_pair p₀ q₀ o P, R.property, x, y, u, v, S, T, h₀, e, h₁.left, h₁.right⟩

variable {J : SquareKit.Cubical.Presheaf.Context.{u+1}} {τ : J ⟶ L} {U' V' : Ordinary.{u+1}}
    {a' : U' ⟶ δ J} {d' : V' ⟶ δ J} {α' : U' ⟶ U} {β' : V' ⟶ V} {c' : U' ⟶ V'}
    (p₁ : IsPullback α' a' a (delta τ)) (q₁ : IsPullback β' d' d (delta τ))
    (o' : c' ≫ d' = a')

theorem change (w : c' ≫ β' = α' ≫ c) :
    let Q := ProofAt.pre p₀ q₀ o p₁ q₁ o' w P
    let R := C.preserve (composite p₁ p₀) (composite q₁ q₀) o' Q
    R.val = delta τ ≫ (C.preserve p₀ q₀ o P).val ∧
    R.val ≫ EquivalenceSpace.forget (Flat.display p) (Flat.display q) =
      delta τ ≫ EquivalenceSpace.transpose (Flat.square p₀) (Flat.square q₀) (mapped_over o) := by
  intro Q R
  have e : R.val = delta τ ≫ (C.preserve p₀ q₀ o P).val := C.preserve_pre p₀ q₀ o P p₁ q₁ o' w
  refine ⟨e, ?_⟩
  rw [e]
  exact (Category.assoc _ _ _).trans
    (congrArg (delta τ ≫ ·) (C.preserve p₀ q₀ o P).property)

end Examples.SmoothFlatEquivProof
