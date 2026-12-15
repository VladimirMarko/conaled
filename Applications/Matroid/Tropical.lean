import Applications.Matroid.Coefficients
import Mathlib.Data.Multiset.Lattice
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Data.Finset.Max

/-! # Multiplicative tropical coefficients -/
set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.Coefficients

/-- Separate tropical nullity from other coefficient structures on the value group. -/
def TropicalValue (Γ : Type*) := Γ

namespace TropicalValue
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

instance : LinearOrderedCommGroupWithZero (TropicalValue Γ) :=
  inferInstanceAs (LinearOrderedCommGroupWithZero Γ)

/-- No occurrence strictly dominates the remaining terms. The empty maximum is zero. -/
instance : NullRelation (TropicalValue Γ) where
  IsNull s := ∀ a t, s = a ::ₘ t → a ≤ t.sup

theorem null_cons {a : TropicalValue Γ} {s : Multiset (TropicalValue Γ)}
    (h : IsNull (a ::ₘ s)) : a ≤ s.sup := h a s rfl

private theorem sup_mem {s : Multiset (TropicalValue Γ)} (h : s.sup ≠ 0) : s.sup ∈ s := by
  have hs : s ≠ 0 := by rintro rfl; simp [bot_eq_zero] at h
  obtain ⟨x,hx,hm⟩ := Multiset.exists_max_image id hs
  rwa [le_antisymm (Multiset.sup_le.mpr hm) (Multiset.le_sup hx)]

/-- Count copies of the maximum with multiplicity, including sums consisting only of zeros. -/
theorem null_iff (s : Multiset (TropicalValue Γ)) :
    IsNull s ↔ s.sup = 0 ∨ 2 ≤ s.count s.sup := by
  constructor
  · intro h
    by_cases hz : s.sup = 0
    · exact Or.inl hz
    right
    have ha := sup_mem hz
    generalize he : s.sup = a at ha hz ⊢
    obtain ⟨t,ht⟩ := Multiset.exists_cons_of_mem ha
    have hm := h a t ht
    rw [ht, Multiset.sup_cons, sup_eq_right.mpr hm] at he
    rw [ht, Multiset.count_cons_self, ← he]
    exact Nat.succ_le_succ (Multiset.count_pos.mpr (sup_mem (he.symm ▸ hz)))
  · intro h a t he
    have ha : a ≤ s.sup := Multiset.le_sup (by simp [he])
    rcases h with hz | hm
    · exact ha.trans (hz.symm ▸ zero_le)
    rw [he] at hm
    by_contra! hn
    rw [Multiset.sup_cons, sup_eq_left.mpr hn.le, Multiset.count_cons_self] at hm
    exact hn.not_ge (Multiset.le_sup (Multiset.count_pos.mp (by omega)))

theorem null_pair (a b : TropicalValue Γ) :
    IsNull (a ::ₘ b ::ₘ 0 : Multiset (TropicalValue Γ)) ↔ a = b := by
  constructor
  · intro h
    apply le_antisymm
    · simpa using null_cons h
    · rw [Multiset.cons_swap] at h
      simpa using null_cons h
  · rintro rfl
    simp [null_iff]

private theorem null_add_left {s t : Multiset (TropicalValue Γ)}
    (h : IsNull s) {a : TropicalValue Γ} (ha : a ∈ s) : a ≤ ((s + t).erase a).sup := by
  rw [Multiset.erase_add_left_pos t ha, Multiset.sup_add]
  exact le_sup_of_le_left (h a _ (Multiset.cons_erase ha).symm)

private theorem sup_mul (a : TropicalValue Γ) (s : Multiset (TropicalValue Γ)) :
    (s.map (a * ·)).sup = a * s.sup := by
  induction s using Multiset.induction_on with
  | empty => simp [bot_eq_zero]
  | cons b t ih =>
    rw [Multiset.map_cons, Multiset.sup_cons, ih, Multiset.sup_cons]
    exact (Monotone.map_max (f := (a * ·)) (fun _ _ h ↦ mul_le_mul_right h a)).symm

instance : Band (TropicalValue Γ) where
  empty := by simp [null_iff, bot_eq_zero]
  zero_cons s := by
    rw [null_iff, null_iff, Multiset.sup_cons, sup_eq_right.mpr zero_le]
    by_cases hz : s.sup = 0
    · simp [hz]
    · simp [hz]
  add {s t} hs ht := by
    intro a u he
    have ha : a ∈ s + t := by simp [he]
    have hu : (s + t).erase a = u := by simp [he]
    rw [← hu]
    rcases Multiset.mem_add.mp ha with ha | ha
    · exact null_add_left hs ha
    · rw [add_comm]
      exact null_add_left ht ha
  scale a {s} hs := by
    intro b t he
    obtain ⟨x,hx,rfl,rfl⟩ := (Multiset.map_eq_cons _ _ _ _).mpr he
    rw [sup_mul]
    exact mul_le_mul_right (hs x _ (Multiset.cons_erase hx).symm) a
  unique_partner a := ⟨a, (null_pair a a).mpr rfl, fun b h ↦ ((null_pair a b).mp h).symm⟩

instance : Tract (TropicalValue Γ) := tractOfBand _

@[simp] theorem epsilon : Tract.epsilon (F := TropicalValue Γ) = 1 :=
  (Tract.eq_epsilon ((null_pair _ _).mpr rfl)).symm

end TropicalValue
end Applications.Matroid.Coefficients
