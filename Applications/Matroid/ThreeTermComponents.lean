import Applications.Matroid.WeakComponents
import Applications.Matroid.WeakFieldChart

/-! # Recovering a field representation on each component of the basis graph -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.FieldPlucker
open Set
variable {k E : Type*} [Field k] {r : ℕ} (p : PluckerCoordinates k E r)
  {b c : Fin r → E}

theorem replacementMinors_eq_of_path (hp : p.ThreeTerm) (hb : p b ≠ 0)
    (x : Fin r → E) (path : BasisPath p.IsBase (range b) (range x)) :
    replacementMinors p hb x = p x :=
  ((agreeNear_replacement p hb).along hp (replacementMinors_strong p hb).weak.2
    path x (by simp)).symm

/-- Propagate in the opposite direction using exchange for the minors.
This rules out extra bases created by the matrix. -/
theorem replacementMinors_eq_of_ne_zero (hp : p.ThreeTerm) (hb : p b ≠ 0)
    (x : Fin r → E) (hx : replacementMinors p hb x ≠ 0) :
    replacementMinors p hb x = p x := by
  have h := (agreeNear_replacement p hb).symm
  exact h.on_support (replacementMinors_strong p hb).weak hp
    ⟨b, rfl, by rw [h b (by simp)]; exact hb⟩ x hx

theorem replacementMinors_isBase_iff (hp : p.ThreeTerm) (hb : p b ≠ 0) (D : Set E) :
    (replacementMinors p hb).IsBase D ↔ BasisPath p.IsBase (range b) D := by
  constructor
  · intro hd
    have he := (agreeNear_replacement p hb) b (by simp)
    have path := BasisPath.of_exchange (replacementMinors_strong p hb).weak.1
      ⟨b, rfl, he ▸ hb⟩ hd (finite_range b)
    apply path.mono
    rintro _ ⟨x,rfl,hx⟩
    exact ⟨x, rfl, (replacementMinors_eq_of_ne_zero p hp hb x hx) ▸ hx⟩
  · intro path
    obtain ⟨x,rfl,hx⟩ := path.finish
    exact ⟨x, rfl, by rw [replacementMinors_eq_of_path p hp hb x path]; exact hx⟩

theorem replacementMinors_eq_zero_iff (hp : p.ThreeTerm) (hb : p b ≠ 0) (x : Fin r → E) :
    replacementMinors p hb x = 0 ↔ ¬ BasisPath p.IsBase (range b) (range x) := by
  rw [← replacementMinors_isBase_iff p hp hb, PluckerCoordinates.isBase_range, not_not]

/-- The field construction by minors computes the intrinsic tract restriction. -/
theorem replacementMinors_eq_component (hp : p.ThreeTerm) (hb : p b ≠ 0) :
    replacementMinors p hb = PluckerCoordinates.component ((p.isBase_range b).mpr hb) := by
  apply PluckerCoordinates.ext
  intro x
  by_cases path : BasisPath p.IsBase (range b) (range x)
  · rw [replacementMinors_eq_of_path p hp hb x path, PluckerCoordinates.component_eq _ path]
  rw [(replacementMinors_eq_zero_iff p hp hb x).mpr path]
  simp [PluckerCoordinates.component,path]

/-- Changing the ordered starting basis inside its component recovers
exactly the same scaled coordinates. -/
theorem replacementMinors_independent (hp : p.ThreeTerm) (hb : p b ≠ 0) (hc : p c ≠ 0)
    (path : BasisPath p.IsBase (range b) (range c)) :
    replacementMinors p hb = replacementMinors p hc := by
  have h := (agreeNear_replacement p hb).along hp (replacementMinors_strong p hb).weak.2 path
  refine AgreeNear.eq (replacementMinors_strong p hb).weak (replacementMinors_strong p hc).weak
    (b := c) (by rw [← h c (by simp)]; exact hc) ?_
  exact fun x hx ↦ (h x hx).symm.trans (agreeNear_replacement p hc x hx)

/-- Bases in distinct components must differ by at least three replacements. -/
theorem basisPath_of_sdiff_le_two (hp : p.ThreeTerm) {B D : Set E}
    (hb : p.IsBase B) (hd : p.IsBase D) (hle : (D \ B).ncard ≤ 2) :
    BasisPath p.IsBase B D :=
  hp.basisPath hb hd hle

/-- Connectedness here concerns the graph on supported bases, even for a
matroid with several components on its ground elements. -/
theorem strong_iff_threeTerm_basisPath :
    p.Strong ↔ p.ThreeTerm ∧ ∀ B D, p.IsBase B → p.IsBase D → BasisPath p.IsBase B D :=
  (weak_iff_strong p).symm.trans p.weak_iff_threeTerm_basisPath

theorem strong_of_threeTerm_of_rank_le_two (hp : p.ThreeTerm) (hr : r ≤ 2) : p.Strong :=
  (weak_iff_strong p).mp (hp.weak_of_rank_le_two hr)

end Applications.Matroid.FieldPlucker
