import Applications.Matroid.SignedDuality
import Applications.Matroid.WeakFieldChart
import Applications.Matroid.CoordinateSplit
import Applications.Matroid.RowSupport

/-! # Normalized rows determined by their values on a basis -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.FieldPlucker
open Function Set Coefficients Coefficients.SignTract
variable {k l E : Type*} [Field k] [Field l] [Fintype E] {r : ℕ}
  {v : E → Fin r → k} {u : E → Fin r → l} {b : Fin r → E}
  (hv : ∃ f, minor v f ≠ 0) (hu : ∃ f, minor u f ≠ 0)

include hv
theorem minor_ne_zero_iff_read :
    minor v b ≠ 0 ↔ Bijective (readCoordinates (rowSpace v) (range b)) := by
  have he := isBase_ofSubspace_iff (range b) (rowSubspace v hv)
  rw [ofSubspace_rowSubspace] at he
  exact ((maximalMinors v hv).isBase_range b).symm.trans he

theorem replacement_row_mem (hb : minor v b ≠ 0) (i : Fin r) :
    (fun e ↦ replacementChart (maximalMinors v hv) b e i) ∈ rowSpace v := by
  let p := maximalMinors v hv
  have hp := maximalMinors_strong v hv
  have he := coordinateSubspace_scalarEquivalent hp
    (maximalMinors_strong (replacementChart p b) (replacement_full p hb))
    ⟨_,replacement_eq p hp.weak hb⟩
  rw [coordinateSubspace_minors,coordinateSubspace_minors] at he
  have hr : rowSpace v = rowSpace (replacementChart p b) := congrArg Subtype.val he
  rw [hr]
  exact Submodule.subset_span ⟨i,rfl⟩

theorem eq_smul_replacement_row (hb : minor v b ≠ 0) {x : E → k}
    (hx : x ∈ rowSpace v) (i : Fin r) (hz : ∀ j, j ≠ i → x (b j) = 0) :
    x = x (b i) • (fun e ↦ replacementChart (maximalMinors v hv) b e i) := by
  apply sub_eq_zero.mp
  apply (injective_read_iff.mp ((minor_ne_zero_iff_read hv).mp hb).1)
    _ ((rowSpace v).sub_mem hx ((rowSpace v).smul_mem _ (replacement_row_mem hv hb i)))
  rintro _ ⟨j,rfl⟩
  by_cases h : j = i <;> simp [replacementChart_basis (maximalMinors v hv) hb,h,hz j]

/-- A minimal row is isolated on a basis by one of its coordinates. -/
theorem minimal_row_basis {x : E → k} (hx : MinimalVector (rowSpace v) x) :
    ∃ b, minor v b ≠ 0 ∧ ∃ i, ∀ j, j ≠ i → x (b j) = 0 := by
  have hc := (column_isCocircuit v hv _).mpr hx.2
  have hm := _root_.Matroid.isCocircuit_iff_minimal.mp hc
  obtain ⟨e,he⟩ := support_nonempty_iff.mpr hx.ne_zero
  have hn : ¬ ∀ B, (columnMatroid v hv).IsBase B → ((support x \ {e}) ∩ B).Nonempty := by
    intro h
    exact (hm.2 h sdiff_subset he).2 rfl
  push Not at hn
  obtain ⟨B,hB,hz⟩ := hn
  obtain ⟨f,hf,hfb⟩ := hm.1 B hB
  obtain ⟨b,rfl,hb⟩ := (show (maximalMinors v hv).IsBase B from hB)
  obtain ⟨i,rfl⟩ := hfb
  have hi := (maximalMinors v hv).injective_of_ne_zero hb
  refine ⟨b,hb,i,fun j hj ↦ notMem_support.mp fun h ↦ ?_⟩
  have hall (t) (ht : b t ∈ support x) : b t = e := by
    by_contra hne
    have ha : b t ∈ (support x \ {e}) ∩ range b := ⟨⟨ht,hne⟩,mem_range_self t⟩
    simp [hz] at ha
  exact hj (hi ((hall j h).trans (hall i hf).symm))

variable [LinearOrder k] [IsStrictOrderedRing k] [LinearOrder l] [IsStrictOrderedRing l]
include hu

theorem minor_ne_zero_of_row_signs (h : signFamily (rowSpace v) = signFamily (rowSpace u))
    (hb : minor v b ≠ 0) : minor u b ≠ 0 := by
  have hr := (minor_ne_zero_iff_read hv).mp hb
  apply (minor_ne_zero_iff_read hu).mpr
  apply bijective_of_read
  · exact (ncard_of_bijective_read hr).trans ((rowSpace_finrank v hv).trans (rowSpace_finrank u hu).symm)
  rw [injective_read_iff]
  intro x hx hz
  have hm : (fun i ↦ signMap l (x i)) ∈ signFamily (rowSpace v) := by
    rw [h]
    exact ⟨x,hx,fun _ ↦ rfl⟩
  obtain ⟨y,hy,he⟩ := hm
  dsimp only at he
  have hyz := injective_read_iff.mp hr.1 y hy fun i hi ↦ by
    rw [← (signMap k).map_eq_zero_iff,he,hz i hi,Hom.map_zero]
  ext i
  rw [Pi.zero_apply,← (signMap l).map_eq_zero_iff,← he,hyz,Pi.zero_apply,Hom.map_zero]

theorem replacement_sign_of_row_signs (h : signFamily (rowSpace v) = signFamily (rowSpace u))
    (hb : minor v b ≠ 0) (i : Fin r) (e : E) :
    signMap k (replacementChart (maximalMinors v hv) b e i) =
      signMap l (replacementChart (maximalMinors u hu) b e i) := by
  let x := fun e ↦ replacementChart (maximalMinors v hv) b e i
  have hm : (fun j ↦ signMap k (x j)) ∈ signFamily (rowSpace u) := by
    rw [← h]
    exact ⟨x,replacement_row_mem hv hb i,fun _ ↦ rfl⟩
  obtain ⟨y,hy,he⟩ := hm
  dsimp only at he
  have hb' := minor_ne_zero_of_row_signs hv hu h hb
  have hz (j) (hj : j ≠ i) : y (b j) = 0 := by
    rw [← (signMap l).map_eq_zero_iff,he]
    simp [x,replacementChart_basis (maximalMinors v hv) hb,hj]
  have hp : signMap l (y (b i)) = 1 := by
    rw [he]
    simp [x,replacementChart_basis (maximalMinors v hv) hb]
  have hy' := congrFun (eq_smul_replacement_row hu hb' hy i hz) e
  change signMap k (x e) = _
  rw [← he,hy',Pi.smul_apply,smul_eq_mul,Hom.map_mul,hp,one_mul]

theorem minimal_row_sign_of_replacements
    (hs : ∀ b, minor v b ≠ 0 → minor u b ≠ 0)
    (hr : ∀ b, minor v b ≠ 0 → ∀ i e, signMap k (replacementChart (maximalMinors v hv) b e i) =
      signMap l (replacementChart (maximalMinors u hu) b e i))
    (x : E → k) (hx : MinimalVector (rowSpace v) x) :
    (fun i ↦ signMap k (x i)) ∈ signFamily (rowSpace u) := by
  obtain ⟨b,hb,i,hz⟩ := minimal_row_basis hv hx
  have he := eq_smul_replacement_row hv hb hx.1 i hz
  obtain ⟨c,hc⟩ : ∃ c : l, signMap l c = signMap k (x (b i)) := by
    rcases lt_trichotomy (x (b i)) 0 with hn|hn|hn
    · exact ⟨-1,by simp [signMap_apply,sign_eq_neg_one_iff.mpr hn]⟩
    · exact ⟨0,by simp [hn]⟩
    exact ⟨1,by simp [signMap_apply,sign_eq_one_iff.mpr hn]⟩
  refine ⟨_,(rowSpace u).smul_mem c (replacement_row_mem hu (hs b hb) i),?_⟩
  intro e
  dsimp only
  rw [congrFun he e,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    Hom.map_mul,Hom.map_mul,hc,hr b hb i e]

end Applications.Matroid.FieldPlucker
