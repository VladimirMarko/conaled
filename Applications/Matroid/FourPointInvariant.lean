import Applications.Matroid.FourPointUnlabelled

/-! # A separating scalar for unlabelled four-point field orbits -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FourPoint
open Coefficients

variable {K L : Type*} [Field K] [Field L]

/-- The scale-free expression keeps its separating power in characteristic two. -/
def invariant (x : Parameter K) : K :=
  (x.val^2 - x.val + 1)^3 / (x.val^2 * (1 - x.val)^2)

theorem difference_factorization {R : Type*} [CommRing R] (x y : R) :
    (x^2-x+1)^3 * (y^2 * (1-y)^2) - (y^2-y+1)^3 * (x^2 * (1-x)^2) =
      (y-x) * (y-(1-x)) * (y*x-1) * (y*(1-x)-1) * (y*x-(x-1)) * (y*(x-1)-x) := by
  ring

theorem invariant_eq_iff (x y : Parameter K) :
    invariant x = invariant y ↔ ∃ σ, transform σ x = y := by
  have hd (t : Parameter K) : t.val^2 * (1-t.val)^2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ t.property.1) (pow_ne_zero _ (sub_ne_zero.mpr t.property.2.symm))
  have hr : (∃ σ, transform σ x = y) ↔ y.val ∈ Set.range (fun σ ↦ (transform σ x).val) :=
    exists_congr fun _ ↦ Subtype.ext_iff
  rw [hr, transform_range, invariant, invariant, div_eq_div_iff (hd x) (hd y),
    ← sub_eq_zero, difference_factorization]
  simp only [mul_eq_zero, sub_eq_zero, Set.mem_insert_iff, Set.mem_singleton_iff,
    ← one_div, eq_div_iff x.property.1, eq_div_iff (sub_ne_zero.mpr x.property.2.symm),
    eq_div_iff (sub_ne_zero.mpr x.property.2), or_assoc]

/-- Recover a parameter from any admissible field pair. -/
def parameterEquiv : NullPair K ≃ Parameter K := strongPairEquiv.symm.trans strongEquiv

theorem parameterEquiv_apply (z : NullPair K) :
    z.val = ((parameterEquiv z).val, 1 - (parameterEquiv z).val) := by
  have h := strongPairEquiv_field (strongPairEquiv.symm z)
  rw [Equiv.apply_symm_apply] at h
  exact h

theorem parameterEquiv_permute (z : NullPair K) (σ : Equiv.Perm (Fin 3)) :
    parameterEquiv (z.permute σ) = transform σ (parameterEquiv z) := by
  have h := transform_ratios σ (parameterEquiv z)
  simp only [parameterEquiv, Equiv.trans_apply, Equiv.symm_apply_apply,
    Equiv.apply_symm_apply] at h
  exact Subtype.ext (congrArg Prod.fst ((parameterEquiv_apply (z.permute σ)).symm.trans h.symm))

theorem invariant_pair_iff (z w : NullPair K) :
    invariant (parameterEquiv z) = invariant (parameterEquiv w) ↔ substitutionRel K z w := by
  rw [invariant_eq_iff]
  exact exists_congr fun σ ↦ by rw [← parameterEquiv_permute, parameterEquiv.injective.eq_iff]

def unlabelledInvariant : Unlabelled K → K :=
  Quotient.lift (fun z ↦ invariant (parameterEquiv z))
    (fun z w h ↦ (invariant_pair_iff z w).mpr h)

theorem unlabelledInvariant_injective : Function.Injective (unlabelledInvariant (K := K)) := by
  intro a b
  induction a, b using Quotient.inductionOn₂ with
  | _ z w => exact fun h ↦ Quotient.sound ((invariant_pair_iff z w).mp h)

theorem invariant_strong (o : StrongOrbits K) :
    unlabelledInvariant (strongUnlabelledEquiv (Quotient.mk _ o)) = invariant (strongEquiv o) := by
  change invariant (strongEquiv (strongPairEquiv.symm (strongPairEquiv o))) = _
  rw [Equiv.symm_apply_apply]

theorem invariant_weak (o : WeakOrbits K) :
    unlabelledInvariant (weakUnlabelledEquiv (Quotient.mk _ o)) = invariant (weakEquiv o) := by
  change invariant (parameterEquiv (weakPairEquiv o)) = _
  have h := (parameterEquiv_apply (weakPairEquiv o)).symm.trans (weakPairEquiv_field o)
  exact congrArg invariant (Subtype.ext (congrArg Prod.fst h))

theorem invariant_map (f : Hom K L) (o : Unlabelled K) :
    unlabelledInvariant (mapUnlabelled f o) = f (unlabelledInvariant o) := by
  induction o using Quotient.inductionOn with
  | _ z =>
    have hp : (parameterEquiv (z.map f)).val = f ((parameterEquiv z).val) := by
      have ha : (parameterEquiv z).val = z.val.1 := congrArg Prod.fst (parameterEquiv_apply z).symm
      rw [ha]
      exact congrArg Prod.fst (parameterEquiv_apply (z.map f)).symm
    change invariant (parameterEquiv (z.map f)) = f.toRingHom (invariant (parameterEquiv z))
    rw [invariant, invariant, hp, map_div₀]
    simp only [map_pow, map_sub, map_add, map_one, map_mul, Hom.toRingHom_apply]

end Applications.Matroid.FourPoint
