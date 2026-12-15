import Applications.Matroid.FourPointSymmetry

/-! # Substitution on four-point orbits by precomposition -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FourPoint
open Coefficients
variable {F : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]

/-- Interchange the two ratios. -/
def exchange : Equiv.Perm (Fin 3) := Equiv.swap 0 1

/-- Interchange the first ratio with the signed denominator. -/
def reciprocal : Equiv.Perm (Fin 3) := Equiv.swap 0 2

theorem six_permutations : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
    {1, exchange, reciprocal, exchange * reciprocal,
      reciprocal * exchange, exchange * reciprocal * exchange} := by
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  decide

theorem six_cases (σ : Equiv.Perm (Fin 3)) :
    σ = 1 ∨ σ = exchange ∨ σ = reciprocal ∨ σ = exchange * reciprocal ∨
      σ = reciprocal * exchange ∨ σ = exchange * reciprocal * exchange := by
  have h := Finset.mem_univ σ
  rwa [six_permutations, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
    Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at h

namespace NullPair

theorem permute_exchange (z : NullPair F) : (z.permute exchange).val = (z.val.2, z.val.1) := by
  change (Tract.epsilon / Tract.epsilon * z.val.2, Tract.epsilon / Tract.epsilon * z.val.1) = _
  rw [div_self Tract.epsilon_ne_zero, one_mul, one_mul]

theorem permute_reciprocal (z : NullPair F) :
    (z.permute reciprocal).val = (z.val.1⁻¹, Tract.epsilon * z.val.2 / z.val.1) := by
  change (Tract.epsilon / z.val.1 * Tract.epsilon, Tract.epsilon / z.val.1 * z.val.2) = _
  rw [div_mul_eq_mul_div, Tract.epsilon_mul_self, one_div, div_mul_eq_mul_div]

/-- Right action, so precomposing first by σ then by τ uses σ * τ. -/
def substitution (σ : Equiv.Perm (Fin 3)) : Equiv.Perm (NullPair F) where
  toFun z := z.permute σ
  invFun z := z.permute σ⁻¹
  left_inv z := by simp [permute_mul]
  right_inv z := by simp [permute_mul]

end NullPair

namespace Universal

def onStrong (σ : Equiv.Perm (Fin 3)) : Equiv.Perm (StrongOrbits F) :=
  strongPairEquiv.permCongr.symm (NullPair.substitution σ)

def onWeak (σ : Equiv.Perm (Fin 3)) : Equiv.Perm (WeakOrbits F) :=
  weakPairEquiv.permCongr.symm (NullPair.substitution σ)

theorem onStrong_apply (σ : Equiv.Perm (Fin 3)) (o : StrongOrbits F) :
    strongPairEquiv (onStrong σ o) = (strongPairEquiv o).permute σ :=
  strongPairEquiv.apply_symm_apply _

theorem onWeak_apply (σ : Equiv.Perm (Fin 3)) (o : WeakOrbits F) :
    weakPairEquiv (onWeak σ o) = (weakPairEquiv o).permute σ :=
  weakPairEquiv.apply_symm_apply _

theorem strong_precompose (f : Hom Carrier F) (σ : Equiv.Perm (Fin 3)) :
    strong (f.comp (endEquiv σ)) = onStrong σ (strong f) := by
  apply strongPairEquiv.injective
  rw [onStrong_apply]
  simp only [strong, Equiv.trans_apply, Equiv.apply_symm_apply, precompose]

theorem weak_precompose (f : Hom Carrier F) (σ : Equiv.Perm (Fin 3)) :
    weak (f.comp (endEquiv σ)) = onWeak σ (weak f) := by
  apply weakPairEquiv.injective
  rw [onWeak_apply]
  simp only [weak, Equiv.trans_apply, Equiv.apply_symm_apply, precompose]

theorem onStrong_mul (σ τ : Equiv.Perm (Fin 3)) :
    onStrong (F := F) (σ * τ) = onStrong τ * onStrong σ := by
  apply Equiv.ext
  intro o
  apply strongPairEquiv.injective
  rw [Equiv.Perm.mul_apply, onStrong_apply, onStrong_apply, onStrong_apply, NullPair.permute_mul]

theorem onWeak_mul (σ τ : Equiv.Perm (Fin 3)) :
    onWeak (F := F) (σ * τ) = onWeak τ * onWeak σ := by
  apply Equiv.ext
  intro o
  apply weakPairEquiv.injective
  rw [Equiv.Perm.mul_apply, onWeak_apply, onWeak_apply, onWeak_apply, NullPair.permute_mul]

end Universal

variable {K : Type*} [Field K]

def transform (σ : Equiv.Perm (Fin 3)) : Equiv.Perm (Parameter K) :=
  strongEquiv.permCongr (Universal.onStrong σ)

theorem transform_ratios (σ : Equiv.Perm (Fin 3)) (x : Parameter K) :
    ((transform σ x).val, 1 - (transform σ x).val) =
      ((strongPairEquiv (strongEquiv.symm x)).permute σ).val := by
  rw [← Universal.onStrong_apply, strongPairEquiv_field]
  rfl

@[simp] theorem transform_one (x : Parameter K) : transform 1 x = x := by
  apply Subtype.ext
  have h := transform_ratios 1 x
  rw [NullPair.permute_one, strongPairEquiv_field, Equiv.apply_symm_apply] at h
  exact congrArg Prod.fst h

theorem transform_mul (σ τ : Equiv.Perm (Fin 3)) (x : Parameter K) :
    transform (σ * τ) x = transform τ (transform σ x) := by
  simp only [transform, Equiv.permCongr_apply, Universal.onStrong_mul, Equiv.Perm.mul_apply,
    Equiv.symm_apply_apply]

theorem transform_exchange (x : Parameter K) : (transform exchange x).val = 1 - x.val := by
  have h := transform_ratios exchange x
  rw [NullPair.permute_exchange, strongPairEquiv_field, Equiv.apply_symm_apply] at h
  exact congrArg Prod.fst h

theorem transform_reciprocal (x : Parameter K) : (transform reciprocal x).val = x.val⁻¹ := by
  have h := transform_ratios reciprocal x
  rw [NullPair.permute_reciprocal, strongPairEquiv_field, Equiv.apply_symm_apply] at h
  exact congrArg Prod.fst h

theorem one_sub_inv_param (x : Parameter K) :
    1 - x.val⁻¹ = (x.val - 1) / x.val := by
  rw [sub_div, div_self x.property.1, one_div]

theorem one_sub_inv_complement (x : Parameter K) :
    1 - (1 - x.val)⁻¹ = x.val / (x.val - 1) := by
  rw [← neg_div_neg_eq, neg_sub, show -x.val = 1 - x.val - 1 by ring,
    sub_div, div_self (sub_ne_zero.mpr x.property.2.symm), one_div]

/-- All six expressions are attained, with coincidences allowed in the image. -/
theorem transform_range (x : Parameter K) :
    Set.range (fun σ ↦ (transform σ x).val) =
      {x.val, 1 - x.val, x.val⁻¹, (1 - x.val)⁻¹, (x.val - 1) / x.val, x.val / (x.val - 1)} := by
  have h₁ := one_sub_inv_param x
  have h₂ := one_sub_inv_complement x
  ext y
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨σ,rfl⟩
    rcases six_cases σ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [transform_mul, transform_exchange, transform_reciprocal, h₁, h₂]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨1, by rw [transform_one]⟩
    · exact ⟨exchange, transform_exchange x⟩
    · exact ⟨reciprocal, transform_reciprocal x⟩
    · exact ⟨exchange * reciprocal, by rw [transform_mul, transform_reciprocal, transform_exchange]⟩
    · exact ⟨reciprocal * exchange, by rw [transform_mul, transform_exchange, transform_reciprocal, h₁]⟩
    · exact ⟨exchange * reciprocal * exchange, by
        rw [transform_mul, transform_exchange, transform_mul, transform_reciprocal, transform_exchange, h₂]⟩

end Applications.Matroid.FourPoint
