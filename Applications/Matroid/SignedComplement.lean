import Applications.Matroid.GrassmannPlucker
import Applications.Matroid.InitialCoefficients

/-! # Signed complements of alternating tract coordinates

An enumeration by two position blocks fixes a reference sign. The right block
indexes the new coordinate and the left block indexes its complementary minor.
-/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.PluckerCoordinates
open Coefficients Equiv Set
variable {F E : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
  {r s : ℕ} (p : PluckerCoordinates F E r)

theorem apply_perm (x : Fin r → E) (σ : Perm (Fin r)) :
    p (x ∘ σ) = InitialTract.signMap (Perm.sign σ) * p x := by
  induction σ using Perm.swap_induction_on' with
  | one => simp
  | mul_swap σ i j hij ih =>
    change p ((x ∘ σ) ∘ Equiv.swap i j) = _
    rw [p.swap _ i j hij, ih, Perm.sign_mul, Perm.sign_swap hij, map_mul,
      show InitialTract.signMap (F := F) (-1) = Tract.epsilon from
        InitialTract.evaluateMonoid_epsilon, mul_comm _ Tract.epsilon, mul_assoc]

namespace SignedComplement
variable (a d : (Fin r ⊕ Fin s) ≃ E)

/-- The sign of the ordered partition d relative to enumeration a. -/
def orientation : F := InitialTract.signMap (Perm.sign (d.trans a.symm))

@[simp] theorem orientation_self : orientation (F := F) a a = 1 := by
  simp [orientation]

theorem orientation_ne_zero : orientation (F := F) a d ≠ 0 :=
  (Group.isUnit _ |>.map InitialTract.signMap).ne_zero

theorem range_left : range (d ∘ Sum.inl) = (range (d ∘ Sum.inr))ᶜ := by
  ext e
  obtain ⟨i,rfl⟩ := d.surjective e
  cases i <;> simp [Set.mem_range]

include a in
theorem complete_left {b : Fin r → E} (hb : Function.Injective b) :
    ∃ d : (Fin r ⊕ Fin s) ≃ E, d ∘ Sum.inl = b := by
  obtain ⟨σ,h⟩ := Perm.exists_extending_pair (a ∘ Sum.inl) b
    (a.injective.comp Sum.inl_injective) hb
  exact ⟨a.trans σ, funext h⟩

include a in
theorem complete_right {c : Fin s → E} (hc : Function.Injective c) :
    ∃ d : (Fin r ⊕ Fin s) ≃ E, d ∘ Sum.inr = c := by
  obtain ⟨σ,h⟩ := Perm.exists_extending_pair (a ∘ Sum.inr) c
    (a.injective.comp Sum.inr_injective) hc
  exact ⟨a.trans σ, funext h⟩

theorem orientation_trans (σ : Perm (Fin r ⊕ Fin s)) :
    orientation (F := F) a (σ.trans d) =
      orientation a d * InitialTract.signMap (Perm.sign σ) := by
  unfold orientation
  rw [← map_mul, ← Perm.sign_trans]
  rfl

private theorem independent (e : (Fin r ⊕ Fin s) ≃ E)
    (h : e ∘ Sum.inr = d ∘ Sum.inr) :
    orientation a e * p (e ∘ Sum.inl) = orientation a d * p (d ∘ Sum.inl) := by
  have hr : range (e ∘ Sum.inl) = range (d ∘ Sum.inl) := by
    rw [range_left,range_left,h]
  have hd := d.injective.comp (Sum.inl_injective (β := Fin s))
  let σ : Perm (Fin r) :=
    ((Equiv.ofInjective _ (e.injective.comp Sum.inl_injective)).trans
      (Set.equivOfEq hr)).trans (Equiv.ofInjective _ hd).symm
  have he : e = (σ.sumCongr 1).trans d := by
    ext x
    cases x with
    | inl i => exact (Equiv.apply_ofInjective_symm hd (Set.equivOfEq hr ⟨_, i, rfl⟩)).symm
    | inr j => exact congrFun h j
  rw [he,orientation_trans, Perm.sign_sumCongr,Perm.sign_one,mul_one]
  change _ * p ((d ∘ Sum.inl) ∘ σ) = _
  rw [apply_perm, mul_assoc, ← mul_assoc (InitialTract.signMap _), ← map_mul]
  rcases Int.units_eq_one_or (Perm.sign σ) with hs | hs <;> simp [hs]

private def value (c : Fin s → E) : F := by
  classical
  exact if h : Function.Injective c then
    let e := (complete_right a h).choose
    orientation a e * p (e ∘ Sum.inl)
  else 0

private theorem value_right :
    value p a (d ∘ Sum.inr) = orientation a d * p (d ∘ Sum.inl) := by
  have h := d.injective.comp (Sum.inr_injective (α := Fin r))
  rw [value, dite_eq_left h]
  exact independent p a d _ (complete_right a h).choose_spec

private theorem value_swap (c : Fin s → E) (i j : Fin s) (hij : i ≠ j) :
    value p a (c ∘ Equiv.swap i j) = Tract.epsilon * value p a c := by
  by_cases hc : Function.Injective c
  · obtain ⟨e,rfl⟩ := complete_right a hc
    let σ := (1 : Perm (Fin r)).sumCongr (Equiv.swap i j)
    change value p a (σ.trans e ∘ Sum.inr) = _
    rw [value_right,value_right,orientation_trans]
    dsimp only [σ]
    rw [Perm.sign_sumCongr,Perm.sign_one,one_mul, Perm.sign_swap hij,
      show InitialTract.signMap (F := F) (-1) = Tract.epsilon from
        InitialTract.evaluateMonoid_epsilon, mul_comm _ Tract.epsilon,mul_assoc]
    rfl
  have hn : ¬ Function.Injective (c ∘ Equiv.swap i j) :=
    fun h => hc (Function.Injective.of_comp_right h (Equiv.swap i j).surjective)
  simp [value, hc, hn]
end SignedComplement

open SignedComplement
variable (a d : (Fin r ⊕ Fin s) ≃ E)

/-- Complementary coordinates with signs relative to the chosen enumeration. -/
def signedComplement : PluckerCoordinates F E s where
  toFun := value p a
  nonzero := by
    obtain ⟨b,hb⟩ := p.nonzero
    obtain ⟨e,rfl⟩ := complete_left a (p.injective_of_ne_zero hb)
    exact ⟨e ∘ Sum.inr, by rw [value_right]; exact mul_ne_zero (orientation_ne_zero a e) hb⟩
  repeated c i j hij he := by
    have hn : ¬ Function.Injective c := fun hc => hij (hc he)
    simp [value, hn]
  swap := value_swap p a

theorem signedComplement_apply :
    p.signedComplement a (d ∘ Sum.inr) = orientation a d * p (d ∘ Sum.inl) :=
  value_right p a d

theorem signedComplement_isBase (B : Set E) :
    (p.signedComplement a).IsBase B ↔ p.IsBase Bᶜ := by
  constructor
  · rintro ⟨c,rfl,hc⟩
    obtain ⟨e,rfl⟩ := complete_right a ((p.signedComplement a).injective_of_ne_zero hc)
    rw [signedComplement_apply] at hc
    exact ⟨_,range_left e, right_ne_zero_of_mul hc⟩
  · rintro ⟨b,hb,hp⟩
    obtain ⟨e,rfl⟩ := complete_left a (p.injective_of_ne_zero hp)
    rw [range_left, compl_inj_iff] at hb
    exact ⟨_,hb, by rw [signedComplement_apply]; exact mul_ne_zero (orientation_ne_zero a e) hp⟩

theorem signedComplement_change :
    p.signedComplement a =
      (p.signedComplement d).scale (Units.mk0 (orientation a d) (orientation_ne_zero a d)) := by
  ext c
  by_cases hc : Function.Injective c
  · obtain ⟨e,rfl⟩ := complete_right a hc
    rw [scale_apply,signedComplement_apply,signedComplement_apply, Units.val_mk0, ← mul_assoc]
    have he : e = (e.trans d.symm).trans d := by ext; simp
    exact congrArg (· * p (e ∘ Sum.inl))
      ((congrArg (orientation a) he).trans (orientation_trans a d _))
  simp [scale_apply,signedComplement,value,hc]

/-- One exchange across the blocks contributes exactly one epsilon, even
when the replacement is dependent. Division is total, so this also holds
with both denominators zero. -/
theorem signedComplement_update (i : Fin r) (j : Fin s) :
    let b := d ∘ Sum.inl
    let c := d ∘ Sum.inr
    p.signedComplement a (Function.update c j (b i)) / p.signedComplement a c =
      Tract.epsilon * (p (Function.update b i (c j)) / p b) := by
  let σ := Equiv.swap (Sum.inl i) (Sum.inr j)
  have hl : σ.trans d ∘ Sum.inl = Function.update (d ∘ Sum.inl) i (d (Sum.inr j)) := by
    funext k
    by_cases h : k = i
    · simp [σ,h]
    · simp [σ,Equiv.swap_apply_of_ne_of_ne, h]
  have hr : σ.trans d ∘ Sum.inr = Function.update (d ∘ Sum.inr) j (d (Sum.inl i)) := by
    funext k
    by_cases h : k = j
    · simp [σ,h]
    · simp [σ,Equiv.swap_apply_of_ne_of_ne, h]
  dsimp only [Function.comp_apply]
  rw [← hr,signedComplement_apply,signedComplement_apply,hl,orientation_trans,
    Perm.sign_swap Sum.inl_ne_inr,show InitialTract.signMap (F := F) (-1) = Tract.epsilon from
      InitialTract.evaluateMonoid_epsilon, mul_assoc,mul_div_mul_left _ _ (orientation_ne_zero a d),
    mul_div_assoc]

end Applications.Matroid.PluckerCoordinates
