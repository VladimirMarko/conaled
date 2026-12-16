import Applications.Matroid.WeakFieldExchange

/-! # Determination of weak field coordinates by one basis and its replacements -/
set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.FieldPlucker
open Set
variable {k E : Type*} [Field k] {r : ℕ} {p q : PluckerCoordinates k E r}

/-- Move the basis of agreement toward a chosen nonzero coordinate of p.
Only p needs basis exchange for this direction, even over an infinite ground. -/
theorem AgreeNear.on_support (hp : p.Weak) (hq : q.ThreeTerm)
    {B : Set E} (hb : p.IsBase B) (h : AgreeNear p q B)
    (x : Fin r → E) (hx : p x ≠ 0) : p x = q x := by
  have ht := (p.isBase_range x).mpr hx
  by_cases hs : B ⊆ range x
  · exact h x (by simp [hp.1.antichain hb ht hs])
  obtain ⟨e,he,hen⟩ := not_subset.mp hs
  obtain ⟨f,⟨hf,hfn⟩,hb'⟩ := hp.1 B (range x) hb ht e ⟨he,hen⟩
  exact AgreeNear.on_support hp hq hb' (h.exchange hp.2 hq hb e f) x hx
termination_by (B \ range x).ncard
decreasing_by
  have hfin : B.Finite := by
    obtain ⟨y,rfl,_⟩ := hb
    exact finite_range y
  apply ncard_lt_ncard _ hfin.sdiff
  rw [insert_sdiff_of_mem _ hf]
  exact ⟨fun _ ha ↦ ⟨ha.1.1,ha.2⟩, fun hs ↦ (hs ⟨he,hen⟩).1.2 rfl⟩

/-- The supports need not be given equal. Propagation on each support rules
out disagreement at every tuple that is nonzero on either side. -/
theorem eq_of_update (hp : p.Weak) (hq : q.Weak) {b : Fin r → E}
    (hb : p b ≠ 0) (he : p b = q b)
    (hu : ∀ i e, p (Function.update b i e) = q (Function.update b i e)) : p = q := by
  have h := agreeNear_of_update hb he hu
  apply PluckerCoordinates.ext
  intro x
  by_cases hx : p x = 0
  · by_cases hy : q x = 0
    · exact hx.trans hy.symm
    · exact (h.symm.on_support hq hp.2 ((q.isBase_range b).mpr (he ▸ hb)) x hy).symm
  · exact h.on_support hp hq.2 ((p.isBase_range b).mpr hb) x hx

/-- The normalized replacements on a common nonzero basis determine the
projective class. No order or finiteness of the ground is required. -/
theorem scalarEquivalent_iff_update (hp : p.Weak) (hq : q.Weak) {b : Fin r → E}
    (hb : p b ≠ 0) (hc : q b ≠ 0) :
    p.ScalarEquivalent q ↔ ∀ i e,
      p (Function.update b i e) / p b = q (Function.update b i e) / q b := by
  constructor
  · rintro ⟨u,rfl⟩ i e
    simp only [PluckerCoordinates.scale_apply, mul_div_mul_left _ _ u.ne_zero]
  · intro hu
    let u := Units.mk0 (p b / q b) (div_ne_zero hb hc)
    refine ⟨u, eq_of_update hp (hq.scale u) hb ?_ ?_⟩
    · exact (div_mul_cancel₀ _ hc).symm
    · intro i e
      change p _ = p b / q b * q _
      rw [div_mul_eq_mul_div, eq_div_iff hc, mul_comm (p b)]
      exact (div_eq_div_iff hb hc).mp (hu i e)

end Applications.Matroid.FieldPlucker
