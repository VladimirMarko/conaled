import SquareKit.Internal.Cubical.SmoothFlatChange

/-! Composition of the two change maps, including paths in the tree object. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits IndexedTree Points Vertical
universe u

namespace Flat
variable {K L H : Presheaf.Context.{u}} {A B C : Ordinary.{u}}
    {p : A ⟶ δ K} {q : B ⟶ δ L} {r : C ⟶ δ H}
    {σ : K ⟶ L} {τ : L ⟶ H} {m : A ⟶ B} {n : B ⟶ C}
    {a : Bool → (δ K ⟶ A)} {b : Bool → (δ L ⟶ B)} {c : Bool → (δ H ⟶ C)}
    (h : IsPullback m p q (StageFilling.delta σ)) (k : ∀ j, a j ≫ m = StageFilling.delta σ ≫ b j)
    (l : IsPullback n q r (StageFilling.delta τ)) (d : ∀ j, b j ≫ n = StageFilling.delta τ ≫ c j)
    (ha : ∀ j, a j ≫ p = 𝟙 _) (hb : ∀ j, b j ≫ q = 𝟙 _) (hc : ∀ j, c j ≫ r = 𝟙 _)

include h l in
theorem composite : IsPullback (m ≫ n) p r (StageFilling.delta (σ ≫ τ)) := h.paste_horiz l

include k d in
theorem endpoints (j) : a j ≫ m ≫ n = StageFilling.delta (σ ≫ τ) ≫ c j := by
  change _ = (StageFilling.delta σ ≫ StageFilling.delta τ) ≫ c j
  rw [← Category.assoc, k, Category.assoc, d, Category.assoc]

theorem change_comp : change (composite h l) = change h ≫ change l :=
  mapTrees_comp (raw_square h).w (raw_square l).w

theorem onTarget_comp :
    onTarget (composite h l) (endpoints k d) = onTarget h k ≫ onTarget l d := by
  exact pathMap_comp (square h).w (change_ends h k) (square l).w (change_ends l d) (change_comp h l)
    (square (composite h l)).w (change_ends (composite h l) (endpoints k d))

theorem change_eq {m' : A ⟶ B} (h' : IsPullback m' p q (StageFilling.delta σ)) (e : m = m') :
    change h = change h' := by subst m'; rfl

theorem onSource_comp :
    onSource (composite h l) (endpoints k d) ha hc = onSource h k ha hb ≫ onSource l d hb hc := by
  have z : pathMap (composite h l).w (endpoints k d) = pathMap h.w k ≫ pathMap l.w d :=
    pathMap_comp h.w k l.w d rfl (composite h l).w (endpoints k d)
  have i := pathMap_square h k ha hb
  have j := pathMap_square l d hb hc
  exact (change_eq (pathMap_square (composite h l) (endpoints k d) ha hc) (composite i j) z).trans
    (change_comp i j)


theorem Exchange.paste {e : Exchange p a} {u : Exchange q b} {v : Exchange r c}
    (s : u.inverse.Restricts e.inverse (onSource h k ha hb) (onTarget h k))
    (t : v.inverse.Restricts u.inverse (onSource l d hb hc) (onTarget l d)) :
    v.inverse.Restricts e.inverse (onSource (composite h l) (endpoints k d) ha hc)
      (onTarget (composite h l) (endpoints k d)) := by
  rw [onSource_comp h k l d ha hb hc, onTarget_comp h k l d]
  exact t.paste s

theorem Exchange.unique {e e' : Exchange p a} {u : Exchange q b}
    (s : u.inverse.Restricts e.inverse (onSource h k ha hb) (onTarget h k))
    (t : u.inverse.Restricts e'.inverse (onSource h k ha hb) (onTarget h k)) : e = e' := by
  obtain ⟨a, c⟩ := VerticalInverse.Restricts.unique (source_square h k ha hb)
    (target_square h k ha hb) s t
  cases e
  cases e'
  dsimp at a c
  cases a
  cases eq_of_heq c
  rfl

end Flat
end SquareKit.Cubical.SmoothModes
