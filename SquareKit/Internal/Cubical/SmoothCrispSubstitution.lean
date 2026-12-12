import SquareKit.Internal.Cubical.SmoothCrispExchange

/-! Classifying a reindexed pair gives the composite crisp parameter. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Flat.Pair
open CategoryTheory Limits IndexedTree Points
universe u
variable {A V : Ordinary.{u}} {p : A ⟶ V} {B C : Ordinary.{u}} {L H : Presheaf.Context.{u}}
    {q : B ⟶ δ L} {m : B ⟶ A} {n : δ L ⟶ V} {b : Bool → (δ L ⟶ B)}
    (h : IsPullback m q p n) (hb : ∀ j, b j ≫ q = 𝟙 _)
    {r : C ⟶ δ H} {f : C ⟶ B} {τ : H ⟶ L} {c : Bool → (δ H ⟶ C)}
    (l : IsPullback f r q (StageFilling.delta τ)) (hc : ∀ j, c j ≫ r = 𝟙 _)
    (d : ∀ j, c j ≫ f = StageFilling.delta τ ≫ b j)

include d in
theorem classify_pre :
    classify p (l.paste_horiz h) hc = τ ≫ classify p h hb := by
  have o (j) : classify p (l.paste_horiz h) hc ≫ endpoint p j =
      (τ ≫ classify p h hb) ≫ endpoint p j := by
    erw [classify_end, Category.assoc, classify_end, ← Category.assoc, d, Category.assoc]
    rfl
  exact pullback.hom_ext (o false) (o true)

include d in
theorem lift_pre :
    lift p (l.paste_horiz h) hc = f ≫ lift p h hb := by
  apply (square p).hom_ext
  · rw [Category.assoc, lift, lift, IsPullback.lift_fst, IsPullback.lift_fst]
  · erw [Category.assoc, (lift_square p h hb).w, (lift_square p (l.paste_horiz h) hc).w,
      classify_pre h hb l hc d, ← Category.assoc, l.w, Category.assoc]
    rfl

private theorem transfer {f' : C ⟶ B} {τ' : H ⟶ L}
    (l' : IsPullback f' r q (StageFilling.delta τ')) (d' : ∀ j, c j ≫ f' = StageFilling.delta τ' ≫ b j)
    (hf : f = f') (ht : τ = τ') {s : Exchange r c} {t : Exchange q b}
    (u : t.inverse.Restricts s.inverse (onSource l d hc hb) (onTarget l d)) :
    t.inverse.Restricts s.inverse (onSource l' d' hc hb) (onTarget l' d') := by
  subst f'
  subst τ'
  exact u

theorem restrict_pre {z : Rule p} {t : Exchange q b} {s : Exchange r c}
    (u : z.inverse.Restricts t.inverse (left h hb) (right h hb))
    (v : t.inverse.Restricts s.inverse (onSource l d hc hb) (onTarget l d)) :
    z.inverse.Restricts s.inverse (left (l.paste_horiz h) hc) (right (l.paste_horiz h) hc) :=
  transfer (over p) _ hc _ (lift_square p (l.paste_horiz h) hc) (lift_end p (l.paste_horiz h) hc)
    (lift_pre h hb l hc d).symm (classify_pre h hb l hc d).symm
    (Exchange.paste l d (lift_square p h hb) (lift_end p h hb) hc hb (over p) v u)

theorem substitute {z : Rule p} {t : Exchange q b} {s : Exchange r c}
    (u : z.inverse.Restricts t.inverse (left h hb) (right h hb))
    (v : z.inverse.Restricts s.inverse (left (l.paste_horiz h) hc) (right (l.paste_horiz h) hc)) :
    t.inverse.Restricts s.inverse (onSource l d hc hb) (onTarget l d) := by
  obtain ⟨w, k⟩ := Exchange.restrict_exists l d hc hb t
  have e := unique (l.paste_horiz h) hc z v (restrict_pre h hb l hc d u k)
  subst s
  exact k
end SquareKit.Cubical.SmoothModes.Flat.Pair
