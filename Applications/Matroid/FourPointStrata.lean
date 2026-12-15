import Applications.Matroid.FourPointRoots

/-! # Exceptional four-point stabilizers in arbitrary characteristic -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FourPoint
variable {K : Type*} [Field K]

def Harmonic (x : Parameter K) : Prop := x.val = -1 ∨ x.val = 2 ∨ 2*x.val = 1

def Equianharmonic (x : Parameter K) : Prop := x.val^2 - x.val + 1 = 0

theorem fixed_exchange (x : Parameter K) : transform exchange x = x ↔ 2*x.val = 1 := by
  rw [Subtype.ext_iff, transform_exchange, sub_eq_iff_eq_add, two_mul, eq_comm]

theorem fixed_reciprocal (x : Parameter K) : transform reciprocal x = x ↔ x.val = -1 := by
  rw [Subtype.ext_iff, transform_reciprocal, ← one_div, div_eq_iff x.property.1,
    ← sq, eq_comm, sq_eq_one_iff]
  exact or_iff_right x.property.2

theorem fixed_conjugate (x : Parameter K) :
    transform (exchange * reciprocal * exchange) x = x ↔ x.val = 2 := by
  rw [Subtype.ext_iff, transform_mul, transform_exchange, transform_mul,
    transform_reciprocal, transform_exchange, one_sub_inv_complement,
    div_eq_iff (sub_ne_zero.mpr x.property.2)]
  constructor
  · intro h
    have he : x.val * (x.val-2) = 0 := by linear_combination -h
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left x.property.1)
  · intro h
    linear_combination -x.val * h

theorem fixed_cycle (x : Parameter K) :
    transform (exchange * reciprocal) x = x ↔ Equianharmonic x := by
  rw [Subtype.ext_iff, transform_mul, transform_reciprocal, transform_exchange, ← one_div,
    div_eq_iff (sub_ne_zero.mpr x.property.2.symm), Equianharmonic]
  constructor <;> intro h <;> linear_combination h

theorem fixed_cycle_reverse (x : Parameter K) :
    transform (reciprocal * exchange) x = x ↔ Equianharmonic x := by
  rw [← fixed_cycle, show reciprocal * exchange = (exchange * reciprocal)⁻¹ by decide,
    ← mem_substitutionStabilizer, ← mem_substitutionStabilizer, Subgroup.inv_mem_iff]

theorem equianharmonic_iff (x : Parameter K) : Equianharmonic x ↔ invariant x = 0 := by
  have hd := mul_ne_zero (pow_ne_zero 2 x.property.1)
    (pow_ne_zero 2 (sub_ne_zero.mpr x.property.2.symm))
  simp [invariant, Equianharmonic, div_eq_zero_iff, hd]

theorem harmonic_iff (x : Parameter K) : Harmonic x ↔ 4 * invariant x = 27 := by
  have hd := mul_ne_zero (pow_ne_zero 2 x.property.1)
    (pow_ne_zero 2 (sub_ne_zero.mpr x.property.2.symm))
  rw [invariant, ← mul_div_assoc, div_eq_iff hd, ← sub_eq_zero,
    show 4 * (x.val^2-x.val+1)^3 - 27 * (x.val^2 * (1-x.val)^2) =
      ((x.val+1)*(x.val-2)*(2*x.val-1))^2 by ring]
  simp [Harmonic, add_eq_zero_iff_eq_neg, sub_eq_zero, or_assoc]

open Classical in
theorem stabilizer_count (x : Parameter K) :
    Nat.card (substitutionStabilizer x) = 1 + (if 2*x.val = 1 then 1 else 0) +
      (if x.val = -1 then 1 else 0) + (if x.val = 2 then 1 else 0) +
      (if Equianharmonic x then 2 else 0) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, six_permutations,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [mem_substitutionStabilizer, transform_one, fixed_exchange, fixed_reciprocal,
    fixed_conjugate, fixed_cycle, fixed_cycle_reverse, ↓reduceIte]
  split_ifs <;> decide

theorem harmonic_parameters [NeZero (2 : K)] (x : Parameter K) :
    Harmonic x ↔ x.val = -1 ∨ x.val = 2 ∨ x.val = 1/2 := by
  rw [Harmonic, eq_div_iff (NeZero.ne (2 : K)), mul_comm]

theorem no_harmonic [CharP K 2] (x : Parameter K) : ¬ Harmonic x := by
  simp [Harmonic, CharTwo.two_eq_zero, CharTwo.neg_eq, x.property.1, x.property.2]

theorem collision (x : Parameter K) :
    Harmonic x ∧ Equianharmonic x ↔ (3 : K) = 0 ∧ x.val = -1 := by
  constructor
  · rintro ⟨hh,he⟩
    have h := (harmonic_iff x).mp hh
    rw [(equianharmonic_iff x).mp he, mul_zero] at h
    have h₃ : (3 : K) = 0 := by
      have hc : (3 : K)^3 = 0 := by rw [show (3 : K)^3 = 27 by norm_num, ← h]
      exact eq_zero_of_pow_eq_zero hc
    have hx : (x.val+1)^2 = 0 := by
      unfold Equianharmonic at he
      linear_combination he + x.val * h₃
    exact ⟨h₃, add_eq_zero_iff_eq_neg.mp (eq_zero_of_pow_eq_zero hx)⟩
  · rintro ⟨h₃,hx⟩
    refine ⟨Or.inl hx, ?_⟩
    rw [Equianharmonic, hx]
    linear_combination h₃

theorem equianharmonic_primitive [NeZero (3 : K)] (x : Parameter K) :
    Equianharmonic x ↔ IsPrimitiveRoot (-x.val) 3 := by
  have h : (-x.val)^3 - 1 = (-x.val-1) * (x.val^2 - x.val + 1) := by ring
  constructor
  · intro he
    have hn : -x.val ≠ 1 := by
      intro hx
      have ha : Harmonic x := Or.inl (neg_eq_iff_eq_neg.mp hx)
      exact NeZero.ne (3 : K) ((collision x).mp ⟨ha,he⟩).1
    have hc : (-x.val)^3 = 1 := sub_eq_zero.mp (by rw [h, he, mul_zero])
    have hr : orderOf (-x.val) = 3 := orderOf_eq_prime_iff.mpr ⟨hc,hn⟩
    rw [← hr]
    exact IsPrimitiveRoot.orderOf _
  · intro he
    rw [he.pow_eq_one, sub_self] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (sub_ne_zero.mpr (he.ne_one (by decide)))

theorem equianharmonic_char_three [CharP K 3] (x : Parameter K) :
    Equianharmonic x ↔ x.val = -1 := by
  have h : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  constructor
  · intro he
    unfold Equianharmonic at he
    have hx : (x.val+1)^2 = 0 := by linear_combination he + x.val * h
    exact add_eq_zero_iff_eq_neg.mp (eq_zero_of_pow_eq_zero hx)
  · exact fun hx ↦ ((collision x).mpr ⟨h,hx⟩).2

theorem count_harmonic (x : Parameter K) (hh : Harmonic x) (he : ¬ Equianharmonic x) :
    Nat.card (substitutionStabilizer x) = 2 := by
  classical
  have hn : (3 : K) ≠ 0 := by
    intro h
    apply he
    apply ((collision x).mpr _).2
    refine ⟨h, ?_⟩
    rcases hh with ha | hb | hc
    · exact ha
    · linear_combination hb + h
    · linear_combination (x.val * h) - hc
  rw [stabilizer_count, ite_eq_right he]
  rcases hh with ha | hb | hc
  · have hb : x.val ≠ 2 := fun h ↦ hn (by linear_combination ha - h)
    have hc : 2*x.val ≠ 1 := fun h ↦ hn (by linear_combination 2*ha - h)
    simp only [ite_eq_right hb, ite_eq_right hc, ite_eq_left ha]
  · have ha : x.val ≠ -1 := fun h ↦ hn (by linear_combination h - hb)
    have hc : 2*x.val ≠ 1 := fun h ↦ hn (by linear_combination h - 2*hb)
    simp only [ite_eq_right ha, ite_eq_right hc, ite_eq_left hb]
  · have ha : x.val ≠ -1 := fun h ↦ hn (by linear_combination 2*h - hc)
    have hb : x.val ≠ 2 := fun h ↦ hn (by linear_combination hc - 2*h)
    simp only [ite_eq_right ha, ite_eq_right hb, ite_eq_left hc]

/-- The first count is the multiplicity of each root. The second counts distinct parameters. -/
def sizes (x : Parameter K) : ℕ × ℕ :=
  (Nat.card (substitutionStabilizer x), Nat.card (parameterOrbit x))

private theorem sizes_of_count (x : Parameter K) {m n : ℕ}
    (hc : Nat.card (substitutionStabilizer x) = m) (hm : n*m = 6) : sizes x = (m,n) := by
  have h := orbit_stabilizer x
  rw [hc] at h
  have hn : 0 < m := Nat.pos_of_ne_zero (fun hz ↦ by simp [hz] at hm)
  exact Prod.ext hc (Nat.mul_right_cancel hn (h.trans hm.symm))

open Classical in
theorem sizes_eq (x : Parameter K) :
    sizes x = if Harmonic x then
        (if Equianharmonic x then (6,1) else (2,3))
      else (if Equianharmonic x then (3,2) else (1,6)) := by
  by_cases hh : Harmonic x
  · rw [ite_eq_left hh]
    by_cases he : Equianharmonic x
    · rw [ite_eq_left he]
      obtain ⟨h₃,ha⟩ := (collision x).mp ⟨hh,he⟩
      have hb : x.val = 2 := by linear_combination ha - h₃
      have hc : 2*x.val = 1 := by linear_combination 2*ha - h₃
      apply sizes_of_count _ _ rfl
      rw [stabilizer_count, ite_eq_left hc, ite_eq_left ha, ite_eq_left hb, ite_eq_left he]
    · rw [ite_eq_right he]
      exact sizes_of_count x (count_harmonic x hh he) rfl
  · rw [ite_eq_right hh]
    unfold Harmonic at hh
    push Not at hh
    rcases hh with ⟨ha,hb,hc⟩
    split <;> rename_i he <;> apply sizes_of_count _ _ rfl <;>
      rw [stabilizer_count] <;> simp [ha, hb, hc, he]

theorem groundStabilizer_iff {P : StrongCoefficientMatroid K (Fin 4) 2}
    (h : Uniform P.native) (p : Equiv.Perm (Fin 4)) :
    p ∈ groundStabilizer (strongEquiv (strongOrbit h)) ↔
      ∃ t : Fin 4 → Kˣ, t • StrongCoefficientMatroid.relabel p P = P := by
  rw [strong_field_iff (uniform_strong_relabel p h) h,
    strongEquiv_apply (uniform_strong_relabel p h), strongEquiv_apply h,
    strongEquiv_relabel, Option.some.injEq, ← Subtype.ext_iff]
  rfl

end Applications.Matroid.FourPoint
