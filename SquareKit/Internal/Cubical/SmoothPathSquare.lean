import SquareKit.Internal.Cubical.SmoothPathMap
import SquareKit.Internal.Cubical.SmoothPathSections

/-! Section path maps carry pullback squares to pullback squares. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Vertical
open CategoryTheory Limits IndexedTree
universe u

section
variable {A B C W V U : Ordinary.{u}} {p : A ⟶ W} {q : B ⟶ V} {r : C ⟶ U}
    {a : Bool → (W ⟶ A)} {b : Bool → (V ⟶ B)} {c : Bool → (U ⟶ C)}
    {m : A ⟶ B} {n : B ⟶ C} {σ : W ⟶ V} {τ : V ⟶ U}
    (h : m ≫ q = p ≫ σ) (k : ∀ j, a j ≫ m = σ ≫ b j)
    (l : n ≫ r = q ≫ τ) (d : ∀ j, b j ≫ n = τ ≫ c j)

theorem pathMap_comp {z : A ⟶ C} (hz : z = m ≫ n)
    (t : z ≫ r = p ≫ σ ≫ τ) (s : ∀ j, a j ≫ z = (σ ≫ τ) ≫ c j) :
    pathMap t s = pathMap h k ≫ pathMap l d := by
  subst z
  apply paths_ext
  · rw [pathMap_over, Category.assoc, pathMap_over, ← Category.assoc _ (proj q b),
      pathMap_over, Category.assoc]
  · rw [pathMap_eval]
    change Vertical.eval (𝟙 _ ≫ pathMap t s) = (Vertical.eval (𝟙 _ ≫ pathMap h k)).post n
    rw [pathMap_eval, pathMap_eval]
    rfl
end

variable {M N W V : Ordinary.{u}} {p : M ⟶ W} {q : N ⟶ V}
    {a : Bool → (W ⟶ M)} {b : Bool → (V ⟶ N)}
    {m : M ⟶ N} {σ : W ⟶ V} (h : IsPullback m p q σ) (k : ∀ j, a j ≫ m = σ ≫ b j)

theorem pathMap_square (ha : ∀ j, a j ≫ p = 𝟙 W) (hb : ∀ j, b j ≫ q = 𝟙 V) :
    IsPullback (pathMap h.w k) (proj p a) (proj q b) σ := by
  have d : Along p (𝟙 _) a := ⟨ha⟩
  have e : Along q (𝟙 _) b := ⟨hb⟩
  obtain ⟨f, l, u⟩ := d.sections
  obtain ⟨g, r, v⟩ := e.sections
  obtain ⟨t, j, w⟩ := d.change e h k
  have o := l.paste_horiz j
  have z : f ≫ t = pathMap h.w k ≫ g := by
    apply e.line_ext
    · rw [o.w, Category.id_comp, Category.assoc, r.w, Category.comp_id, pathMap_over]
    · rw [Along.line_pre, w, Along.line_pre _ g, v]
      change (d.line f).post m = eval (𝟙 _ ≫ pathMap h.w k)
      rw [pathMap_eval, u]
  rw [z, Category.id_comp] at o
  exact o.of_right (pathMap_over h.w k) r
end SquareKit.Cubical.SmoothModes.Vertical
