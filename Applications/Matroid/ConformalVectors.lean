import Applications.Matroid.MinimalVectors
import Applications.Matroid.FieldOrder

/-! # Minimal vectors conforming to a prescribed sign pattern -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.FieldPlucker
open Function Set Coefficients.SignTract
variable {k E : Type*} [Field k] [LinearOrder k] [IsStrictOrderedRing k]
  {x y z : E → k} {W : Submodule k (E → k)}

/-- Every nonzero coordinate of y has the same sign as in x. -/
def Conformal (y x : E → k) : Prop :=
  ∀ i ∈ support y, 0 < y i / x i

theorem conformal_iff_sign :
    Conformal y x ↔ ∀ i ∈ support y, signMap k (y i) = signMap k (x i) := by
  simp only [Conformal,signMap_apply]
  refine forall_congr' fun i ↦ forall_congr' fun hi ↦ ?_
  rw [div_pos_iff]
  rcases lt_or_gt_of_ne (mem_support.mp hi) with hn | hp
  · rw [sign_eq_neg_one_iff.mpr hn,eq_comm,sign_eq_neg_one_iff]
    simp [hn,hn.not_gt]
  rw [sign_eq_one_iff.mpr hp,eq_comm,sign_eq_one_iff]
  simp [hp,hp.not_gt]

omit [IsStrictOrderedRing k] in
theorem Conformal.subset (h : Conformal y x) : support y ⊆ support x := by
  intro i hi
  have hp := h i hi
  exact fun he ↦ by simp [he] at hp

theorem Conformal.trans (hy : Conformal y x) (hz : Conformal x z) : Conformal y z :=
  conformal_iff_sign.mpr fun i hi ↦ ((conformal_iff_sign.mp hy) i hi).trans
    ((conformal_iff_sign.mp hz) i (hy.subset hi))

theorem Conformal.smul {a : k} (ha : 0 < a) (hy : Conformal y x) : Conformal (a • y) x := by
  intro i hi
  rw [support_const_smul_of_ne_zero _ _ ha.ne'] at hi
  rw [Pi.smul_apply,smul_eq_mul,mul_div_assoc]
  exact mul_pos ha (hy i hi)

/-- A direction need only agree in sign somewhere. The largest ratio
sets the first positive step at which a coordinate vanishes. -/
theorem exists_conformal_step (hf : (support x).Finite) (hs : support y ⊆ support x)
    (hp : ∃ e, 0 < y e / x e) :
    ∃ a : k, 0 < a ∧ Conformal (x - a • y) x ∧ support (x - a • y) ⊂ support x := by
  obtain ⟨e,he⟩ := hp
  have hex : e ∈ support x := fun h ↦ by simp [h] at he
  obtain ⟨i,hi,hm⟩ := exists_max_image _ (fun j ↦ y j / x j) hf ⟨e,hex⟩
  let m := y i / x i
  have hm0 : 0 < m := he.trans_le (hm e hex)
  have ht : support (x - m⁻¹ • y) ⊆ support x := by
    intro j hj
    by_contra hn
    have hn' : j ∉ support y := fun h ↦ hn (hs h)
    exact hj (by simp [notMem_support.mp hn,notMem_support.mp hn'])
  have hr (j : E) (hj : j ∈ support x) :
      (x - m⁻¹ • y) j / x j = 1 - (y j / x j) / m := by
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_div,div_self (mem_support.mp hj)]
    ring
  refine ⟨m⁻¹,inv_pos.mpr hm0,?_,ht,?_⟩
  · intro j hj
    have h := ht hj
    have hn := div_ne_zero (mem_support.mp hj) (mem_support.mp h)
    rw [hr j h] at hn ⊢
    exact lt_of_le_of_ne (sub_nonneg.mpr ((div_le_one hm0).mpr (hm j h))) (Ne.symm hn)
  intro h
  have hn := div_ne_zero (mem_support.mp (h hi)) (mem_support.mp hi)
  rw [hr i hi,div_self hm0.ne',sub_self] at hn
  exact hn rfl

/-- A conformal vector of minimal nonempty support is minimal even
among vectors with unrestricted sign patterns. -/
theorem exists_conformal_minimal (hx : x ∈ W) (hf : (support x).Finite) (hn : x ≠ 0) :
    ∃ y, MinimalVector W y ∧ Conformal y x := by
  let S := {s : Set E | ∃ y ∈ W, y ≠ 0 ∧ Conformal y x ∧ support y = s}
  have hs : S.Finite := by
    apply hf.powerset.subset
    rintro _ ⟨y,_,_,hy,rfl⟩
    exact hy.subset
  have hr : Conformal x x := fun _ hi ↦ by rw [div_self (mem_support.mp hi)]; exact one_pos
  obtain ⟨_,⟨y,hy,hny,hc,rfl⟩,hm⟩ :=
    hs.exists_minimal ⟨support x,x,hx,hn,hr,rfl⟩
  refine ⟨y,⟨hy,⟨y,hy,hny,rfl⟩,?_⟩,hc⟩
  rintro _ ⟨z,hz,hnz,rfl⟩ hzy
  obtain ⟨e,he⟩ := support_nonempty_iff.mpr hnz
  let b := y e / z e
  have hb : b ≠ 0 := div_ne_zero (hzy he) he
  have hs' : support (b • z) ⊆ support y := by
    rwa [support_const_smul_of_ne_zero _ _ hb]
  have hp : 0 < (b • z) e / y e := by
    rw [Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ (mem_support.mp he),
      div_self (mem_support.mp (hzy he))]
    exact one_pos
  obtain ⟨a,_,ha,ht⟩ := exists_conformal_step (hf.subset hc.subset) hs' ⟨e,hp⟩
  by_cases hzero : y - a • b • z = 0
  · have heq := sub_eq_zero.mp hzero
    intro i hi
    by_contra h
    exact hi (by rw [heq]; simp [notMem_support.mp h])
  exact (ht.2 (hm ⟨_,W.sub_mem hy (W.smul_mem a (W.smul_mem b hz)),hzero,
    ha.trans hc,rfl⟩ ht.subset)).elim

end Applications.Matroid.FieldPlucker
