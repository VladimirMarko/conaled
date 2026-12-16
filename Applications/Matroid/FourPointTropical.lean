import Applications.Matroid.FourPointUnlabelled
import Applications.Matroid.TropicalValuation

/-! # The three arms of the tropical four-point space -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FourPoint.Tropical
open Coefficients TropicalValue
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

/-- The closed end at one is shared by all three arms. -/
abbrev Radius (Γ : Type*) [LinearOrderedCommGroupWithZero Γ] := Set.Ioc (0 : Γ) 1

def first (a : Radius Γ) : NullPair (TropicalValue Γ) :=
  ⟨(ofValue a.val, 1), a.property.1.ne', one_ne_zero, by
    rw [epsilon, null_iff]
    have h : ofValue a.val ≤ 1 := a.property.2
    right
    simp [sup_eq_right.mpr h, Multiset.count_cons]⟩

/-- The three labelled pairs at a given radius arise by permuting one representative. -/
theorem permute_first (a : Radius Γ) (z : NullPair (TropicalValue Γ)) :
    substitutionRel _ (first a) z ↔
      z.val = (ofValue a.val, 1) ∨ z.val = (1, ofValue a.val) ∨
      z.val = (ofValue a.val⁻¹, ofValue a.val⁻¹) := by
  constructor
  · rintro ⟨σ,rfl⟩
    rcases six_cases σ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [← NullPair.permute_mul, NullPair.permute_exchange,
        NullPair.permute_reciprocal, first, one_div, show ofValue a.val⁻¹ = (ofValue a.val)⁻¹ from rfl]
  · rintro (h | h | h)
    · exact ⟨1, by rw [NullPair.permute_one]; exact Subtype.ext h.symm⟩
    · refine ⟨exchange, Subtype.ext ?_⟩
      rw [NullPair.permute_exchange, h]
      rfl
    · refine ⟨reciprocal, Subtype.ext ?_⟩
      rw [NullPair.permute_reciprocal, h]
      simp only [first, epsilon, one_mul, one_div]
      rfl

private theorem bounds {x y : TropicalValue Γ} (h : IsNull (x ::ₘ y ::ₘ 1 ::ₘ 0)) :
    (x ≤ y ∨ x ≤ 1) ∧ (y ≤ x ∨ y ≤ 1) ∧ (1 ≤ x ∨ 1 ≤ y) := by
  have hx := null_cons h
  rw [Multiset.cons_swap] at h
  have hy := null_cons h
  rw [Multiset.cons_swap x, Multiset.cons_swap] at h
  have ho := null_cons h
  simpa only [Multiset.sup_cons, Multiset.sup_zero, sup_bot_eq,
    show ∀ x y : TropicalValue Γ, x ⊔ y = max x y from fun _ _ ↦ rfl, le_max_iff,
    or_comm (a := 1 ≤ y)] using And.intro hx (And.intro hy ho)

/-- Each tropical null pair lies on one of the three arms. -/
theorem normal_form (z : NullPair (TropicalValue Γ)) :
    ∃ a : Radius Γ, substitutionRel _ (first a) z := by
  obtain ⟨⟨x,y⟩,hx,hy,h⟩ := z
  change IsNull (x ::ₘ y ::ₘ Tract.epsilon ::ₘ 0) at h
  rw [epsilon] at h
  obtain ⟨h₁,h₂,h₃⟩ := bounds h
  have xp : 0 < x := lt_of_le_of_ne zero_le (Ne.symm hx)
  have yp : 0 < y := lt_of_le_of_ne zero_le (Ne.symm hy)
  rcases lt_trichotomy x y with lt | eq | gt
  · have ey := le_antisymm (h₂.resolve_left lt.not_ge) (h₃.elim (·.trans lt.le) id)
    refine ⟨⟨value x,xp,lt.le.trans ey.le⟩, (permute_first _ _).mpr (Or.inl ?_)⟩
    exact Prod.ext rfl ey
  · have ho : 1 ≤ x := h₃.elim id (·.trans eq.ge)
    refine ⟨⟨(value x)⁻¹,inv_pos.mpr xp,inv_le_one_of_one_le₀ ho⟩,
      (permute_first _ _).mpr (Or.inr (Or.inr ?_))⟩
    change (x,y) = (x⁻¹⁻¹,x⁻¹⁻¹)
    rw [inv_inv, eq]
  · have ex := le_antisymm (h₁.resolve_left gt.not_ge) (h₃.elim id (·.trans gt.le))
    refine ⟨⟨value y,yp,gt.le.trans ex.le⟩, (permute_first _ _).mpr (Or.inr (Or.inl ?_))⟩
    exact Prod.ext ex rfl

theorem first_eq_iff (a b : Radius Γ) :
    substitutionRel _ (first a) (first b) ↔ a = b := by
  rw [permute_first]
  change (b.val, (1 : Γ)) = (a.val, 1) ∨ (b.val, (1 : Γ)) = (1, a.val) ∨
    (b.val, (1 : Γ)) = (a.val⁻¹, a.val⁻¹) ↔ _
  simp only [Prod.mk.injEq, one_eq_inv, Subtype.ext_iff, and_true]
  constructor
  · rintro (h | ⟨hb,ha⟩ | ⟨hb,ha⟩)
    · exact h.symm
    · exact ha.symm.trans hb.symm
    · rw [ha, inv_one] at hb
      exact ha.trans hb.symm
  · exact fun h ↦ Or.inl h.symm

/-- Forgetting labels collapses the three arms exactly along their common radius. -/
def unlabelledEquiv : Radius Γ ≃ Unlabelled (TropicalValue Γ) :=
  Equiv.ofBijective (fun a ↦ Quotient.mk (substitutionRel _) (first a)) (by
    constructor
    · intro a b h
      exact (first_eq_iff a b).mp (Quotient.exact h)
    · intro o
      induction o using Quotient.inductionOn with
      | _ z =>
        obtain ⟨a,ha⟩ := normal_form z
        exact ⟨a,Quotient.sound ha⟩)

theorem radius_eq (a : Radius Γ) (z : NullPair (TropicalValue Γ)) :
    unlabelledEquiv.symm (Quotient.mk (substitutionRel _) z) = a ↔
      substitutionRel _ (first a) z := by
  rw [Equiv.symm_apply_eq, eq_comm]
  exact Quotient.eq

/-- One common center and three disjoint open arms. -/
abbrev Tripod (Γ : Type*) [LinearOrderedCommGroupWithZero Γ] :=
  Option (Fin 3 × Set.Ioo (0 : Γ) 1)

def radius : Tripod Γ → Radius Γ
  | none => ⟨1,zero_lt_one,le_rfl⟩
  | some (_,a) => ⟨a.val,a.property.1,a.property.2.le⟩

def point (t : Tripod Γ) : NullPair (TropicalValue Γ) :=
  let z := first (radius t)
  match t with
  | none => z
  | some (i,_) => ![z, z.permute exchange, z.permute reciprocal] i

theorem forget_point (t : Tripod Γ) :
    Quotient.mk (substitutionRel _) (point t) = unlabelledEquiv (radius t) := by
  symm
  apply Quotient.sound
  rcases t with _ | ⟨i,a⟩
  · exact ⟨1,NullPair.permute_one _⟩
  · fin_cases i
    · exact ⟨1,NullPair.permute_one _⟩
    · exact ⟨exchange,rfl⟩
    · exact ⟨reciprocal,rfl⟩

private theorem point_injective : Function.Injective (point (Γ := Γ)) := by
  intro t u h
  have hr : radius t = radius u := unlabelledEquiv.injective (by
    rw [← forget_point, ← forget_point, h])
  rcases t with _ | ⟨i,a⟩ <;> rcases u with _ | ⟨j,b⟩
  · rfl
  · exact (b.property.2.ne' (congrArg Subtype.val hr)).elim
  · exact (a.property.2.ne (congrArg Subtype.val hr)).elim
  have hab : a = b := by
    have he := congrArg Subtype.val hr
    exact Subtype.ext he
  subst b
  have hn : ofValue a.val ≠ 1 := a.property.2.ne
  have he := congrArg Subtype.val h
  fin_cases i <;> fin_cases j <;> first | rfl | simp [point, radius, NullPair.permute_exchange,
    NullPair.permute_reciprocal, first, hn, Ne.symm hn, one_div] at he

private theorem point_surjective : Function.Surjective (point (Γ := Γ)) := by
  intro z
  obtain ⟨a,ha⟩ := normal_form z
  rcases a.property.2.eq_or_lt with h | h
  · refine ⟨none, Subtype.ext ?_⟩
    rcases (permute_first _ _).mp ha with e | e | e <;> rw [e,h] <;> simp [point,radius,first,ofValue] <;> rfl
  · let b : Set.Ioo (0 : Γ) 1 := ⟨a.val,a.property.1,h⟩
    rcases (permute_first _ _).mp ha with e | e | e
    · exact ⟨some (0,b),Subtype.ext e.symm⟩
    · refine ⟨some (1,b),Subtype.ext ?_⟩
      rw [e]
      exact NullPair.permute_exchange (first a)
    · refine ⟨some (2,b),Subtype.ext ?_⟩
      change ((first a).permute reciprocal).val = _
      rw [e,NullPair.permute_reciprocal]
      simp only [first,epsilon,one_mul,one_div]
      rfl

def pairEquiv : Tripod Γ ≃ NullPair (TropicalValue Γ) :=
  Equiv.ofBijective point ⟨point_injective,point_surjective⟩

def labelledEquiv : Tripod Γ ≃ StrongOrbits (TropicalValue Γ) :=
  pairEquiv.trans strongPairEquiv.symm

end Applications.Matroid.FourPoint.Tropical
