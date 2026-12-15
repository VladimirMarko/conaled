import Applications.Matroid.FourPointImage

/-! # Root multiplicities of the four-point invariant -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FourPoint
open Equiv Polynomial
variable {K : Type*} [Field K]

theorem six_prod {A : Type*} [CommMonoid A] (f : Perm (Fin 3) → A) :
    ∏ σ, f σ = f 1 * (f exchange * (f reciprocal * (f (exchange * reciprocal) *
      (f (reciprocal * exchange) * f (exchange * reciprocal * exchange))))) := by
  rw [six_permutations, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]

private theorem scaled_factor (a b : K) (hb : b ≠ 0) :
    C b * (X - C (a / b)) = X * C b - C a := by
  rw [mul_sub, ← map_mul, mul_div_cancel₀ _ hb, mul_comm]

private theorem expanded (x : Parameter K) :
    fiberPolynomial (invariant x) = (X - C x.val) * (X - C (1 - x.val)) *
      (X - C (1 / x.val)) * (X - C (1 / (1-x.val))) *
      (X - C ((x.val-1) / x.val)) * (X - C (x.val / (x.val-1))) := by
  have hx := x.property.1
  have hy := sub_ne_zero.mpr x.property.2.symm
  have hz := sub_ne_zero.mpr x.property.2
  have hd := mul_ne_zero (pow_ne_zero 2 hx) (pow_ne_zero 2 hy)
  have hn : C (x.val^2 * (1-x.val)^2) ≠ (0 : K[X]) := C_ne_zero.mpr hd
  have h := difference_factorization (C x.val) (X : K[X])
  have hi : C (x.val^2 * (1-x.val)^2) * C (invariant x) = C ((x.val^2-x.val+1)^3) := by
    rw [← map_mul, invariant, mul_div_cancel₀ _ hd]
  apply mul_left_cancel₀ hn
  rw [fiberPolynomial, mul_sub, ← mul_assoc _ (C (invariant x)), hi]
  have hr := scaled_factor 1 x.val hx
  have hs := scaled_factor 1 (1-x.val) hy
  have ht := scaled_factor (x.val-1) x.val hx
  have hu := scaled_factor x.val (x.val-1) hz
  simp only [map_sub, map_one] at hr hs ht hu
  simp only [map_mul, map_pow, map_sub, map_one, map_add]
  rw [← hr, ← hs, ← ht, ← hu] at h
  linear_combination -h

theorem fiber_factorization (x : Parameter K) :
    fiberPolynomial (invariant x) = ∏ σ, (X - C (transform σ x).val) := by
  rw [expanded, six_prod]
  simp only [transform_one, transform_mul, transform_exchange, transform_reciprocal, one_sub_inv_param, one_sub_inv_complement,
    one_div, mul_assoc]

theorem fiber_roots (x : Parameter K) :
    (fiberPolynomial (invariant x)).roots =
      Finset.univ.val.map (fun σ ↦ (transform σ x).val) := by
  rw [fiber_factorization, ← roots_multiset_prod_X_sub_C
    (Finset.univ.val.map (fun σ ↦ (transform σ x).val)), Multiset.map_map]
  rfl

theorem fiber_splits (x : Parameter K) : (fiberPolynomial (invariant x)).Splits := by
  rw [splits_iff_card_roots, fiber_roots, Multiset.card_map, Finset.card_val,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin, natDegree_fiberPolynomial]
  rfl

theorem fiber_monic (x : Parameter K) : (fiberPolynomial (invariant x)).Monic := by
  rw [fiber_factorization]
  exact monic_prod_X_sub_C (fun σ ↦ (transform σ x).val) _

theorem splits_of_root {a y : K} (h : (fiberPolynomial a).IsRoot y) :
    (fiberPolynomial a).Splits := by
  obtain ⟨t,_,rfl⟩ := (root_iff a y).mp h
  exact fiber_splits t

/-- Use the inverse to turn substitution into a left action. -/
@[instance_reducible] def parameterAction : MulAction (Perm (Fin 3)) (Parameter K) where
  smul σ x := transform σ⁻¹ x
  one_smul x := by change transform (1 : Perm (Fin 3))⁻¹ x = x; simp
  mul_smul σ τ x := by
    change transform (σ * τ)⁻¹ x = transform σ⁻¹ (transform τ⁻¹ x)
    rw [mul_inv_rev, transform_mul]

attribute [local instance] parameterAction

local instance : MulAction (Perm (Fin 4)) (Parameter K) :=
  MulAction.compHom _ matchingHom

def substitutionStabilizer (x : Parameter K) : Subgroup (Perm (Fin 3)) :=
  MulAction.stabilizer _ x

def groundStabilizer (x : Parameter K) : Subgroup (Perm (Fin 4)) :=
  MulAction.stabilizer _ x

def parameterOrbit (x : Parameter K) : Set (Parameter K) := MulAction.orbit (Perm (Fin 3)) x

theorem mem_substitutionStabilizer (σ : Perm (Fin 3)) (x : Parameter K) :
    σ ∈ substitutionStabilizer x ↔ transform σ x = x := by
  change transform σ⁻¹ x = x ↔ _
  rw [← (transform σ (K := K)).injective.eq_iff, ← transform_mul, inv_mul_cancel, transform_one,
    eq_comm]

theorem mem_groundStabilizer (p : Perm (Fin 4)) (x : Parameter K) :
    p ∈ groundStabilizer x ↔ matchingHom p ∈ substitutionStabilizer x := Iff.rfl

theorem mem_parameterOrbit (x y : Parameter K) :
    y ∈ parameterOrbit x ↔ invariant x = invariant y := by
  rw [invariant_eq_iff]
  change (∃ σ : Perm (Fin 3), transform σ⁻¹ x = y) ↔ _
  exact inv_surjective.exists

theorem multiplicity_eq_stabilizer (x : Parameter K) :
    rootMultiplicity x.val (fiberPolynomial (invariant x)) = Nat.card (substitutionStabilizer x) := by
  classical
  rw [← count_roots, fiber_roots, Multiset.count_map, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  apply congrArg Multiset.card
  apply Multiset.filter_congr
  intro σ _
  rw [mem_substitutionStabilizer, Subtype.ext_iff, eq_comm]

theorem multiplicity_at_root {a y : K} (h : (fiberPolynomial a).IsRoot y) :
    ∃ t : Parameter K, t.val = y ∧ rootMultiplicity y (fiberPolynomial a) =
      Nat.card (substitutionStabilizer t) := by
  obtain ⟨t,rfl,rfl⟩ := (root_iff a y).mp h
  exact ⟨t,rfl,multiplicity_eq_stabilizer t⟩

theorem orbit_stabilizer (x : Parameter K) :
    Nat.card (parameterOrbit x) * Nat.card (substitutionStabilizer x) = 6 := by
  classical
  unfold parameterOrbit substitutionStabilizer
  let := Fintype.ofEquiv _ (MulAction.orbitEquivQuotientStabilizer (Perm (Fin 3)) x).symm
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    MulAction.card_orbit_mul_card_stabilizer_eq_card_group, Fintype.card_perm, Fintype.card_fin]
  rfl

theorem ground_order (x : Parameter K) :
    Nat.card (groundStabilizer x) = 4 * Nat.card (substitutionStabilizer x) := by
  classical
  have h : MulAction.orbit (Perm (Fin 4)) x = parameterOrbit x := by
    ext y
    change (∃ p, (matchingHom p) • x = y) ↔ ∃ σ : Perm (Fin 3), σ • x = y
    constructor
    · rintro ⟨p,hp⟩; exact ⟨_,hp⟩
    · rintro ⟨σ,hσ⟩
      obtain ⟨p,rfl⟩ := matchingHom_surjective σ
      exact ⟨p,hσ⟩
  have he : Nat.card (parameterOrbit x) * Nat.card (groundStabilizer x) = 24 := by
    rw [← h]
    unfold groundStabilizer
    let := Fintype.ofEquiv _ (MulAction.orbitEquivQuotientStabilizer (Perm (Fin 4)) x).symm
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      MulAction.card_orbit_mul_card_stabilizer_eq_card_group, Fintype.card_perm, Fintype.card_fin]
    rfl
  have hn : Nat.card (parameterOrbit x) ≠ 0 := by
    intro hz
    have h6 := orbit_stabilizer x
    simp [hz] at h6
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn)
  rw [he, mul_left_comm, orbit_stabilizer]
  rfl

end Applications.Matroid.FourPoint
