import Applications.Matroid.ModularCorrespondence
import Applications.Matroid.RescalingStabilizer

/-! # Opposite label rescalings of circuit and cocircuit signatures -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid
open Coefficients FieldPlucker Function Set
variable {F E : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
  {r s m : ℕ} (t : E → Fˣ)

def diagonal (t : E → Fˣ) (x : E → F) (i : E) : F := (t i).val * x i

omit [NullRelation F] [Tract F] in
theorem diagonal_support (x : E → F) : support (diagonal t x) = support x := by
  ext; simp [diagonal,mem_support]

omit [NullRelation F] [Tract F] in
theorem diagonal_inverse (x : E → F) : diagonal t⁻¹ (diagonal t x) = x := by
  funext i
  simp [diagonal]

omit [Tract F] in
theorem OrthogonalUpTo.diagonal_iff [Fintype E] {X Y : Set (E → F)} :
    OrthogonalUpTo (diagonal t⁻¹ '' X) (diagonal t '' Y) m ↔ OrthogonalUpTo X Y m := by
  have he (x y : E → F) (i) : diagonal t⁻¹ x i * diagonal t y i = x i * y i := by
    rw [diagonal,diagonal,Pi.inv_apply,Units.val_inv_eq_inv_val,mul_mul_mul_comm,
      inv_mul_cancel₀ (t i).ne_zero,one_mul]
  constructor
  · intro h x hx y hy hn
    simpa only [he] using h _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)
      (by rwa [diagonal_support,diagonal_support])
  rintro h _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hn
  rw [diagonal_support,diagonal_support] at hn
  simp only [he]
  exact h x hx y hy hn

namespace PluckerCoordinates
variable (p : PluckerCoordinates F E r)

theorem replacement_rescale (b : Fin r → E) (i : Fin r) (e : E) :
    replacementChart (p.rescale t) b e i =
      (t e / t (b i)).val * replacementChart p b e i := by
  cases r with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [replacementChart_eq_cons,replacementChart_eq_cons,rescale_apply,rescale_apply,
      mul_div_mul_comm,← Units.val_div_eq_div_val,Fin.prod_univ_succ,Fin.prod_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,mul_div_mul_right_eq_div]

theorem cocircuitVectors_rescale :
    (p.rescale t).cocircuitVectors = diagonal t '' p.cocircuitVectors := by
  ext x
  constructor
  · rintro ⟨b,hb,i,a,rfl⟩
    refine ⟨_,⟨b,by rw [rescale_apply] at hb; exact right_ne_zero_of_mul hb,i,a / t (b i),rfl⟩,?_⟩
    funext e
    rw [diagonal,replacement_rescale,Units.val_div_eq_div_val,Units.val_div_eq_div_val]
    simp only [div_eq_mul_inv]
    simp only [mul_assoc,mul_left_comm]
  rintro ⟨_,⟨b,hb,i,a,rfl⟩,rfl⟩
  refine ⟨b,by rw [rescale_apply]; exact mul_ne_zero (Units.ne_zero _) hb,i,a * t (b i),?_⟩
  funext e
  rw [diagonal,replacement_rescale,Units.val_mul,Units.val_div_eq_div_val,
    ← mul_assoc,← mul_assoc,mul_assoc a.val,mul_div_cancel₀ _ (t _).ne_zero]
  simp only [mul_assoc,mul_left_comm]

/-- The product over the full ground is a single global unit in the
signed complement, so only inverse label factors survive normalization. -/
theorem circuitVectors_rescale (a : (Fin r ⊕ Fin s) ≃ E) (hp : p.Weak) :
    (p.rescale t).circuitVectors a = diagonal t⁻¹ '' p.circuitVectors a := by
  let := Fintype.ofEquiv _ a
  have h := (hp.signedComplement a).rescale t⁻¹
  rw [circuitVectors,signedComplement_rescale,
    (scalarEquivalent_iff_cocircuitVectors (h.scale (∏ i, t i)) h).mp ⟨_,rfl⟩,
    cocircuitVectors_rescale]
  rfl

variable {p}

theorem Bounded.relabel {D : Type*} (e : E ≃ D) (h : p.Bounded m) :
    (p.relabel e).Bounded m := by
  cases r with
  | zero => trivial
  | succ n =>
    intro x y hxy
    rw [show (p.relabel e).relationTerms x y = p.relationTerms (e.symm ∘ x) (e.symm ∘ y)
      from funext (relationTerms_relabel e p x y)]
    apply h
    rwa [Set.range_comp,Set.range_comp,← Set.image_sdiff e.symm.injective,
      Set.ncard_image_of_injective _ e.symm.injective]

variable [Fintype E] (hp : p.Weak)
include hp

/-- The two smallest positive cutoffs agree here because the coordinates
already satisfy the weak laws. -/
theorem modular_iff_bounded (a : (Fin r ⊕ Fin s) ≃ E) (m : ℕ) :
    ModularElimination (p.circuitVectors a) m ↔ p.Bounded m := by
  have h := (ModularElimination.iff_expansion (m := m) (signaturePair a hp).circuits
    (p.native_ground hp))
  by_cases hm : 3 ≤ m
  · exact h.trans (expansion_iff_bounded a hp hm)
  have h₃ := (ModularElimination.iff_expansion (m := 3) (signaturePair a hp).circuits
    (p.native_ground hp)).mpr ((expansion_iff_bounded a hp le_rfl).mpr
      (p.bounded_three_iff.mpr hp.2))
  exact iff_of_true (fun _ _ _ _ b hn => h₃ b (by omega)) (p.bounded_two.mono (by omega))

theorem modular_rescale_iff (a : (Fin r ⊕ Fin s) ≃ E) :
    ModularElimination ((p.rescale t).circuitVectors a) m ↔
      ModularElimination (p.circuitVectors a) m := by
  rw [modular_iff_bounded (hp.rescale t) a,modular_iff_bounded hp a,
    bounded_iff_orthogonal a (hp.rescale t),bounded_iff_orthogonal a hp,
    circuitVectors_rescale t p a hp,cocircuitVectors_rescale,OrthogonalUpTo.diagonal_iff]

theorem modular_map {G : Type*} [CommGroupWithZero G] [NullRelation G] [Tract G]
    (a : (Fin r ⊕ Fin s) ≃ E) (g : Hom F G) (h : ModularElimination (p.circuitVectors a) m) :
    ModularElimination ((p.map g).circuitVectors a) m := by
  rw [modular_iff_bounded (hp.map g) a,bounded_iff_orthogonal a (hp.map g)]
  exact orthogonal_map a g ((bounded_iff_orthogonal a hp m).mp
    ((modular_iff_bounded hp a m).mp h))

end PluckerCoordinates
end Applications.Matroid
