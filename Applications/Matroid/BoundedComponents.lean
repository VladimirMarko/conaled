import Applications.Matroid.BoundedRelations
import Applications.Matroid.WeakComponents

/-! # Detecting longer relations across basis components -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.PluckerCoordinates
open Set Coefficients
variable {F E : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
  {r m : ℕ} {p : PluckerCoordinates F E r}

theorem Bounded.componentGap (hp : p.Bounded m) : p.ComponentGap m :=
  fun _ _ hb hd ↦ hp.basisPath hb hd

theorem Bounded.component (hp : p.Bounded m) (hm : 2 ≤ m) {B : Set E} (hb : p.IsBase B) :
    (component hb).Bounded m := by
  cases r with
  | zero => trivial
  | succ n => exact fun x y hd ↦ hp.componentGap.component_null hm hd hb (hp x y hd)

/-- If components are sufficiently far apart, a supported deletion
selects one component on which to test the entire relation. -/
theorem bounded_iff_components (p : PluckerCoordinates F E r) (hm : 2 ≤ m) :
    p.Bounded m ↔ p.ComponentGap m ∧ ∀ B, ∀ hb : p.IsBase B, (component hb).Bounded m := by
  refine ⟨fun hp ↦ ⟨hp.componentGap,fun _ hb ↦ hp.component hm hb⟩,?_⟩
  rintro ⟨hg,h⟩
  cases r with
  | zero => trivial
  | succ n =>
    intro x y hd
    by_cases hn : ∃ j : Fin (n+2), p.IsBase (range (x ∘ j.succAbove))
    · obtain ⟨j,hj⟩ := hn
      rw [← hg.relationTerms hm hd hj (j := j) (.refl hj)]
      exact h _ hj x y hd
    exact null_of_no_deletion hn

/-- A pair attaining the gap gives an explicit failed relation for every
choice of outgoing label. Its index difference is exactly m + 1. -/
theorem ComponentGap.failure {n : ℕ} {q : PluckerCoordinates F E (n+1)}
    (hg : q.ComponentGap m) {v w : Fin (n+1) → E} (hv : q v ≠ 0) (hw : q w ≠ 0)
    (hd : (range w \ range v).ncard = m)
    (hn : ¬ BasisPath q.IsBase (range v) (range w)) (i : Fin (n+1)) (hi : v i ∉ range w) :
    (range (Fin.cons (v i) w) \ range (v ∘ i.succAbove)).ncard = m + 1 ∧
      ¬ NullFamily (q.relationTerms (Fin.cons (v i) w) (v ∘ i.succAbove)) := by
  refine ⟨by rw [exchange_index_size (q.injective_of_ne_zero hv) i hi,hd],?_⟩
  intro h
  obtain ⟨y,hy,he⟩ := q.exchange_of_null hv hw i hi h
  have hdec := gap_decreases (finite_range w)
    (show v i ∈ range v \ range w from ⟨mem_range_self i,hi⟩) hy
  have step := (BasisPath.refl ((q.isBase_range v).mpr hv)).step (v i) y
    (mem_range_self i) hy.2 he
  exact hn (step.trans (hg he ((q.isBase_range w).mpr hw) (hdec.trans_eq hd)))

end Applications.Matroid.PluckerCoordinates
