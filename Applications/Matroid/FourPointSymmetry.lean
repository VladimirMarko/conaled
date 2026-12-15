import Applications.Matroid.FourPointUniversal

/-! # The six self-maps of the universal four-point tract -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FourPoint
open Coefficients
variable {F G : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
  [CommGroupWithZero G] [NullRelation G] [Tract G]

namespace NullPair

def terms (z : NullPair F) : Fin 3 → F := ![z.val.1, z.val.2, Tract.epsilon]

theorem terms_ne_zero (z : NullPair F) (i : Fin 3) : z.terms i ≠ 0 := by
  fin_cases i
  · exact z.property.1
  · exact z.property.2.1
  · exact Tract.epsilon_ne_zero

omit [CommGroupWithZero F] [Tract F] in
private theorem family_iff (v : Fin 3 → F) :
    NullFamily v ↔ IsNull (v 0 ::ₘ v 1 ::ₘ v 2 ::ₘ 0) := by
  unfold NullFamily
  rw [show (Finset.univ : Finset (Fin 3)).val = (0 ::ₘ 1 ::ₘ 2 ::ₘ 0) by decide]
  rfl

def factor (z : NullPair F) (σ : Equiv.Perm (Fin 3)) : F :=
  Tract.epsilon / z.terms (σ 2)

theorem factor_ne_zero (z : NullPair F) (σ : Equiv.Perm (Fin 3)) : z.factor σ ≠ 0 :=
  div_ne_zero Tract.epsilon_ne_zero (z.terms_ne_zero _)

theorem normalize (z : NullPair F) (σ : Equiv.Perm (Fin 3)) :
    z.factor σ * z.terms (σ 2) = Tract.epsilon :=
  div_mul_cancel₀ _ (z.terms_ne_zero _)

/-- Permute the triple, then scale to restore the third entry. -/
def permute (z : NullPair F) (σ : Equiv.Perm (Fin 3)) : NullPair F :=
  ⟨(z.factor σ * z.terms (σ 0), z.factor σ * z.terms (σ 1)),
    mul_ne_zero (z.factor_ne_zero _) (z.terms_ne_zero _),
    mul_ne_zero (z.factor_ne_zero _) (z.terms_ne_zero _), by
      have h : NullFamily z.terms := (family_iff _).mpr z.property.2.2
      have h' := (family_iff _).mp ((nullFamily_reindex σ _).mpr h)
      have ht := Tract.scale (Units.mk0 _ (z.factor_ne_zero σ)) h'
      simpa only [Multiset.map_cons, Multiset.map_zero, Units.val_mk0, Function.comp_apply,
        normalize] using ht⟩

theorem terms_permute (z : NullPair F) (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    (z.permute σ).terms i = z.factor σ * z.terms (σ i) := by
  fin_cases i
  · rfl
  · rfl
  · exact (z.normalize σ).symm

theorem eq_permute {z w : NullPair F} {σ : Equiv.Perm (Fin 3)} {a : F}
    (h : ∀ i, w.terms i = a * z.terms (σ i)) : w = z.permute σ := by
  have ha : z.factor σ = a := (div_eq_iff (z.terms_ne_zero _)).mpr (h 2)
  apply Subtype.ext
  exact Prod.ext (by rw [← ha] at h; exact h 0) (by rw [← ha] at h; exact h 1)

@[simp] theorem permute_one (z : NullPair F) : z.permute 1 = z := by
  symm
  exact eq_permute (a := 1) (fun i ↦ (one_mul _).symm)

theorem permute_mul (z : NullPair F) (σ τ : Equiv.Perm (Fin 3)) :
    (z.permute σ).permute τ = z.permute (σ * τ) := by
  apply eq_permute (a := (z.permute σ).factor τ * z.factor σ)
  intro i
  rw [terms_permute, terms_permute, mul_assoc, Equiv.Perm.mul_apply]

theorem terms_map (f : Hom F G) (z : NullPair F) (i : Fin 3) :
    (z.map f).terms i = f (z.terms i) := by
  fin_cases i
  · rfl
  · rfl
  · exact f.map_epsilon.symm

theorem map_permute (f : Hom F G) (z : NullPair F) (σ : Equiv.Perm (Fin 3)) :
    (z.permute σ).map f = (z.map f).permute σ := by
  apply eq_permute (a := f (z.factor σ))
  intro i
  rw [terms_map, terms_permute, f.map_mul, terms_map]

end NullPair

namespace Universal

private theorem distinct : Function.Injective generators.terms := by
  rw [show generators.terms = ![X,Y,ε] by simp [NullPair.terms, generators]]
  intro i j
  revert i j
  decide

private theorem ratios_distinct :
    ∀ i j k l : Fin 3, i ≠ j → k ≠ l →
      generators.terms i / generators.terms j = generators.terms k / generators.terms l →
      i = k ∧ j = l := by
  rw [show generators.terms = ![X,Y,ε] by simp [NullPair.terms, generators]]
  decide

private theorem indexed (z : NullPair Carrier) :
    ∃ a : Carrier, a ≠ 0 ∧ (Finset.univ.val.map z.terms) =
      Finset.univ.val.map (fun i ↦ a * generators.terms i) := by
  have h := z.property.2.2
  simp only [null_iff, tract_epsilon] at h
  simp [-Multiset.cons_zero, z.property.1, z.property.2.1] at h
  rcases h with h | ⟨a, ha, h | h⟩
  · simp at h
  · have := congrArg Multiset.card h
    simp at this
  · refine ⟨a, ha, ?_⟩
    rw [show (Finset.univ : Finset (Fin 3)).val = (0 ::ₘ 1 ::ₘ 2 ::ₘ 0) by decide]
    change z.val.1 ::ₘ z.val.2 ::ₘ Tract.epsilon ::ₘ 0 =
      a*X ::ₘ a*Y ::ₘ a*Tract.epsilon ::ₘ 0
    simp only [tract_epsilon]
    exact h

private theorem permute_surjective : Function.Surjective generators.permute := by
  intro z
  obtain ⟨a, ha, h⟩ := indexed z
  have he (i : Fin 3) : ∃ j, z.terms i = a * generators.terms j := by
    have hm : z.terms i ∈ Finset.univ.val.map z.terms := Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
    rw [h] at hm
    obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hm
    exact ⟨j, hj.symm⟩
  choose p hp using he
  have hs : Function.Surjective p := by
    intro j
    have hm : a * generators.terms j ∈ Finset.univ.val.map (fun i ↦ a * generators.terms i) :=
      Multiset.mem_map.mpr ⟨j, by simp, rfl⟩
    rw [← h] at hm
    obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hm
    exact ⟨i, distinct (mul_left_cancel₀ ha ((hp i).symm.trans hi))⟩
  let σ := Equiv.ofBijective p ((Fintype.bijective_iff_surjective_and_card p).mpr ⟨hs,rfl⟩)
  exact ⟨σ, (NullPair.eq_permute (σ := σ) hp).symm⟩

theorem first_injective : Function.Injective (fun σ ↦ (generators.permute σ).val.1) := by
  intro σ τ h
  have eq : generators.terms (σ 0) / generators.terms (σ 2) =
      generators.terms (τ 0) / generators.terms (τ 2) := by
    rw [← mul_div_mul_left _ _ (generators.factor_ne_zero σ),
        ← mul_div_mul_left (generators.terms (τ 0)) _ (generators.factor_ne_zero τ),
        NullPair.normalize, NullPair.normalize]
    exact congrArg (· / Tract.epsilon) h
  obtain ⟨h₀,h₂⟩ := ratios_distinct _ _ _ _ (σ.injective.ne (by decide))
    (τ.injective.ne (by decide)) eq
  apply Equiv.ext
  intro i
  fin_cases i
  · exact h₀
  · have a := σ.injective.ne (show (1 : Fin 3) ≠ 0 by decide)
    have b := σ.injective.ne (show (1 : Fin 3) ≠ 2 by decide)
    have c := τ.injective.ne (show (1 : Fin 3) ≠ 0 by decide)
    have d := τ.injective.ne (show (1 : Fin 3) ≠ 2 by decide)
    have e := τ.injective.ne (show (0 : Fin 3) ≠ 2 by decide)
    change σ 1 = τ 1
    omega
  · exact h₂

def permutationEquiv : Equiv.Perm (Fin 3) ≃ NullPair Carrier :=
  Equiv.ofBijective generators.permute
    ⟨fun _ _ h ↦ first_injective (congrArg (fun z : NullPair Carrier ↦ z.val.1) h),
      permute_surjective⟩

def endEquiv : Equiv.Perm (Fin 3) ≃ Hom Carrier Carrier :=
  permutationEquiv.trans pairEquiv.symm

theorem precompose (f : Hom Carrier F) (σ : Equiv.Perm (Fin 3)) :
    pairEquiv (f.comp (endEquiv σ)) = (pairEquiv f).permute σ := by
  rw [natural, endEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact NullPair.map_permute f generators σ

@[simp] theorem endEquiv_one : endEquiv 1 = Hom.id Carrier := by
  apply pairEquiv.injective
  rw [← Hom.id_comp (endEquiv 1), precompose, NullPair.permute_one]

theorem endEquiv_mul (σ τ : Equiv.Perm (Fin 3)) :
    endEquiv (σ * τ) = (endEquiv σ).comp (endEquiv τ) := by
  apply pairEquiv.injective
  rw [precompose, endEquiv, Equiv.trans_apply, Equiv.trans_apply,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact (generators.permute_mul σ τ).symm

theorem invertible (f : Hom Carrier Carrier) :
    ∃ g : Hom Carrier Carrier, f.comp g = Hom.id Carrier ∧ g.comp f = Hom.id Carrier := by
  obtain ⟨σ, rfl⟩ := endEquiv.surjective f
  exact ⟨endEquiv σ⁻¹, by simp [← endEquiv_mul]⟩

/-- The six endomorphisms already differ on the single universal generator X. -/
theorem determined_by_X (f g : Hom Carrier Carrier) (h : f X = g X) : f = g := by
  obtain ⟨σ,rfl⟩ := endEquiv.surjective f
  obtain ⟨τ,rfl⟩ := endEquiv.surjective g
  apply congrArg endEquiv
  apply first_injective
  have he (ρ : Equiv.Perm (Fin 3)) :
      endEquiv ρ X = (generators.permute ρ).val.1 := lift_X _
  exact (he σ).symm.trans (h.trans (he τ))

theorem card_end : Nat.card (Hom Carrier Carrier) = 6 := by
  rw [← Nat.card_congr endEquiv, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rfl

end Universal
end Applications.Matroid.FourPoint
