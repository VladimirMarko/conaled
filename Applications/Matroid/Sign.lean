import Applications.Matroid.Coefficients
import Mathlib.Basic.Sign.Defs

/-! # The tract of signs -/
set_option autoImplicit false
set_option warningAsError true

namespace Applications.Matroid.Coefficients

/-- A sum of signs is null if both nonzero signs occur or neither does. -/
instance : NullRelation SignType where
  IsNull s := (1 ∈ s ↔ -1 ∈ s)

namespace SignTract

theorem null_iff (s : Multiset SignType) : IsNull s ↔ (1 ∈ s ↔ -1 ∈ s) := Iff.rfl

instance : Tract SignType where
  empty := by simp [null_iff]
  zero_cons s := by simp [null_iff]
  one_not_null := by simp [null_iff]
  scale a s h := by
    rw [null_iff] at h ⊢
    have ha : (a : SignType) = 1 ∨ (a : SignType) = -1 := by
      have hn := a.ne_zero
      revert hn
      generalize (a : SignType) = x
      cases x <;> decide
    rcases ha with ha | ha
    · simpa [ha] using h
    · have hm (x : SignType) : x ∈ s.map ((a : SignType) * ·) ↔ -x ∈ s := by
        rw [ha, Multiset.mem_map]
        simp [neg_eq_iff_eq_neg]
      rw [hm, hm, neg_neg]
      exact h.symm
  unique_partner_one := by
    refine ⟨-1, by simp [null_iff], ?_⟩
    intro b h
    simpa [null_iff, eq_comm] using h

theorem epsilon : Tract.epsilon (F := SignType) = -1 :=
  (Tract.eq_epsilon (by simp [null_iff])).symm

end SignTract
end Applications.Matroid.Coefficients
