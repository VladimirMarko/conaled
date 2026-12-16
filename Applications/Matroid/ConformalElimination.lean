import Applications.Matroid.ConformalDecomposition

/-! # Eliminating a coordinate without losing a prescribed sign -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.FieldPlucker
open Function Set Coefficients Coefficients.SignTract
variable {k E : Type*} [Field k] [LinearOrder k] [IsStrictOrderedRing k]
  {x y : E → k} {W : Submodule k (E → k)} {e f : E}

/-- Some conformal summand passes through any specified nonzero label. -/
theorem exists_conformal_at (hx : x ∈ W) (hfin : (support x).Finite) (hf : f ∈ support x) :
    ∃ z, MinimalVector W z ∧ Conformal z x ∧ f ∈ support z := by
  obtain ⟨l,hl,_,hw⟩ := conformal_decomposition hx hfin
  by_contra! hn
  apply hf
  let L : (E → k) →ₗ[k] k := LinearMap.proj f
  change L x = 0
  rw [← hl,map_list_sum]
  apply List.sum_eq_zero
  intro a ha
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
  exact notMem_support.mp (hn z (hw z hz).1 (hw z hz).2)

private theorem positive_factor {a b : k} (ha : signMap k a ≠ 0)
    (hab : signMap k a = -signMap k b) : 0 < -a / b := by
  rw [signMap_apply,signMap_apply] at hab
  have h := mt ((signMap k).map_eq_zero_iff a).mpr ha
  rw [div_pos_iff]
  rcases lt_or_gt_of_ne h with hn | hp
  · rw [sign_eq_neg_one_iff.mpr hn,neg_inj] at hab
    exact Or.inl ⟨neg_pos.mpr hn,sign_eq_one_iff.mp hab.symm⟩
  rw [sign_eq_one_iff.mpr hp,eq_comm,neg_eq_iff_eq_neg] at hab
  exact Or.inr ⟨neg_neg_of_pos hp,sign_eq_neg_one_iff.mp hab⟩

private theorem sum_sign {a b : k} (h : a + b ≠ 0) :
    signMap k (a + b) = signMap k a ∨ signMap k (a + b) = signMap k b := by
  simp only [signMap_apply]
  rcases lt_or_gt_of_ne h with hn | hp
  · rw [sign_eq_neg_one_iff.mpr hn]
    rcases lt_or_ge a 0 with ha | ha
    · exact Or.inl (sign_eq_neg_one_iff.mpr ha).symm
    exact Or.inr (sign_eq_neg_one_iff.mpr (by linarith : b < 0)).symm
  rw [sign_eq_one_iff.mpr hp]
  rcases lt_or_ge 0 a with ha | ha
  · exact Or.inl (sign_eq_one_iff.mpr ha).symm
  exact Or.inr (sign_eq_one_iff.mpr (by linarith : 0 < b)).symm

private theorem keep_sign {a b : k} (ha : signMap k a ≠ 0)
    (h : signMap k b = 0 ∨ signMap k b = signMap k a) :
    signMap k (a + b) = signMap k a := by
  rcases h with h | h
  · rw [((signMap k).map_eq_zero_iff b).mp h,add_zero]
  have hn := mt ((signMap k).map_eq_zero_iff a).mpr ha
  simp only [signMap_apply] at h ⊢
  rcases lt_or_gt_of_ne hn with hn | hp
  · rw [sign_eq_neg_one_iff.mpr hn] at h ⊢
    exact sign_eq_neg_one_iff.mpr (add_neg hn (sign_eq_neg_one_iff.mp h))
  rw [sign_eq_one_iff.mpr hp] at h ⊢
  exact sign_eq_one_iff.mpr (add_pos hp (sign_eq_one_iff.mp h))

/-- Cancel opposite signs at e. At f the first input is nonzero and the
second is zero or agrees. Interchange the inputs to retain a sign from
the second alone. -/
theorem conformal_elimination (hx : x ∈ W) (hy : y ∈ W)
    (hfin : (support x).Finite) (hfin' : (support y).Finite)
    (he : signMap k (x e) ≠ 0) (hop : signMap k (x e) = -signMap k (y e))
    (hf : signMap k (x f) ≠ 0)
    (hkeep : signMap k (y f) = 0 ∨ signMap k (y f) = signMap k (x f)) :
    ∃ z, MinimalVector W z ∧ z e = 0 ∧ signMap k (z f) = signMap k (x f) ∧
      ∀ i ∈ support z, signMap k (z i) = signMap k (x i) ∨ signMap k (z i) = signMap k (y i) := by
  let t := -x e / y e
  have ht : 0 < t := positive_factor he hop
  have hs (i : E) : signMap k ((t • y) i) = signMap k (y i) := by
    rw [Pi.smul_apply,smul_eq_mul,Hom.map_mul,signMap_apply t,sign_eq_one_iff.mpr ht,one_mul]
  have hu : (support (x + t • y)).Finite := by
    refine (hfin.union hfin').subset ?_
    rw [← support_const_smul_of_ne_zero t y ht.ne']
    exact support_add _ _
  have huf : signMap k ((x + t • y) f) = signMap k (x f) := by
    rw [Pi.add_apply]
    exact keep_sign hf (by rwa [hs])
  have hn : f ∈ support (x + t • y) := by
    intro h
    exact hf (huf.symm.trans (((signMap k).map_eq_zero_iff _).mpr h))
  obtain ⟨z,hz,hc,hzf⟩ := exists_conformal_at (W.add_mem hx (W.smul_mem t hy)) hu hn
  refine ⟨z,hz,?_,(conformal_iff_sign.mp hc f hzf).trans huf,?_⟩
  · have hye : y e ≠ 0 := by
      intro h
      simp [h] at hop
      exact he (((signMap k).map_eq_zero_iff _).mpr hop)
    by_contra h
    exact hc.subset h (by simp [t,div_mul_cancel₀ _ hye])
  intro i hi
  rw [conformal_iff_sign.mp hc i hi,← hs i,Pi.add_apply]
  exact sum_sign (hc.subset hi)

end Applications.Matroid.FieldPlucker
