import Applications.Matroid.Tropical
import Mathlib.RingTheory.Valuation.Basic

/-! # Valuations as coefficient maps into the multiplicative tropical idyll -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.Coefficients.TropicalValue
variable {Γ : Type*}

/-- View an ordinary value as a tropical coefficient. -/
def ofValue (x : Γ) : TropicalValue Γ := x

/-- Read the underlying value in the ordered group with zero. -/
def value (x : TropicalValue Γ) : Γ := x

@[simp] theorem value_ofValue (x : Γ) : value (ofValue x) = x := rfl

@[simp] theorem ofValue_value (x : TropicalValue Γ) : ofValue (value x) = x := rfl

variable {R S : Type*} [CommRing R] [CommRing S] [LinearOrderedCommGroupWithZero Γ]

private theorem sum_bound (v : Valuation R Γ) (s : Multiset R) :
    ofValue (v s.sum) ≤ (s.map (fun x ↦ ofValue (v x))).sup := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.sum_zero, map_zero]
    rw [Multiset.map_zero, Multiset.sup_zero, bot_eq_zero]
    exact le_refl (0 : Γ)
  | cons a t ih =>
    rw [Multiset.sum_cons, Multiset.map_cons, Multiset.sup_cons]
    exact le_trans (show ofValue (v (a + t.sum)) ≤ ofValue (v a) ⊔ ofValue (v t.sum) from
      v.map_add _ _) (sup_le_sup_left ih _)

/-- Each summand of a zero sum is the negative of the sum of the remaining terms. -/
def ofValuation (v : Valuation R Γ) : Hom R (TropicalValue Γ) where
  toMonoidWithZeroHom := v.toMonoidWithZeroHom
  map_null {s} hs := by
    classical
    intro b t he
    change s.map (fun x ↦ ofValue (v x)) = b ::ₘ t at he
    obtain ⟨a,ha,rfl,rfl⟩ := (Multiset.map_eq_cons _ _ _ _).mpr he
    have h : a + (s.erase a).sum = 0 := by
      rw [← Multiset.sum_cons, Multiset.cons_erase ha]
      exact hs
    have he : v a = v (s.erase a).sum := (congrArg v (eq_neg_of_add_eq_zero_left h)).trans (v.map_neg _)
    rw [he]
    exact sum_bound v _

@[simp] theorem ofValuation_apply (v : Valuation R Γ) (x : R) :
    ofValuation v x = ofValue (v x) := rfl

theorem map_neg (f : Hom R (TropicalValue Γ)) (x : R) : f (-x) = f x := by
  apply (null_pair _ _).mp
  have h := f.map_null (s := -x ::ₘ x ::ₘ 0) (by simp)
  change IsNull ((-x ::ₘ x ::ₘ 0 : Multiset R).map f) at h
  simpa only [Multiset.map_cons, Multiset.map_zero] using h

/-- The tropical bound on the first term of the image of −(x+y), x, y. -/
def toValuation (f : Hom R (TropicalValue Γ)) : Valuation R Γ where
  toMonoidWithZeroHom := f.toMonoidWithZeroHom
  map_add_le_max' x y := by
    have h := f.map_null (s := -(x+y) ::ₘ x ::ₘ y ::ₘ 0) (by simp)
    change IsNull ((-(x+y) ::ₘ x ::ₘ y ::ₘ 0 : Multiset R).map f) at h
    simp only [Multiset.map_cons, Multiset.map_zero, map_neg] at h
    have hb := null_cons h
    rw [Multiset.sup_cons, Multiset.sup_cons, Multiset.sup_zero, sup_bot_eq] at hb
    exact hb

@[simp] theorem toValuation_apply (f : Hom R (TropicalValue Γ)) (x : R) :
    toValuation f x = value (f x) := rfl

/-- Valuations with a specified target, retaining their actual values. -/
def valuationEquiv : Valuation R Γ ≃ Hom R (TropicalValue Γ) where
  toFun := ofValuation
  invFun := toValuation
  left_inv _ := Valuation.ext fun _ ↦ rfl
  right_inv _ := Hom.ext fun _ ↦ rfl

theorem ofValuation_comap (g : S →+* R) (v : Valuation R Γ) :
    ofValuation (v.comap g) = (ofValuation v).comp (Hom.ofRingHom g) := Hom.ext fun _ ↦ rfl

theorem toValuation_comp (g : S →+* R) (f : Hom R (TropicalValue Γ)) :
    toValuation (f.comp (Hom.ofRingHom g)) = (toValuation f).comap g := Valuation.ext fun _ ↦ rfl

end Applications.Matroid.Coefficients.TropicalValue
