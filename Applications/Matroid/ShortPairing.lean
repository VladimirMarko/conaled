import Applications.Matroid.ShortNull
import Mathlib.Tactic.LinearCombination

/-! # Four nonzero terms in the short-generated idyll of a field -/
set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.Coefficients.ShortNull
open Multiset
variable {K : Type*} [Field K] {a b c d : K}

theorem generated_pair (h : a + b = 0) : Generated (a ::ₘ b ::ₘ 0) := by
  classical
  apply Generated.short
  · simpa [ring_null_iff] using h
  unfold nonzeroCount
  exact (countP_le_card _ _).trans (by simp)

/-- A null four-term sum with no zero entry must split into two
opposite pairs. The total and the partner of the first entry suffice. -/
theorem generated_four_iff (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    Generated (a ::ₘ b ::ₘ c ::ₘ d ::ₘ 0) ↔
      a + b + c + d = 0 ∧ (a + b = 0 ∨ a + c = 0 ∨ a + d = 0) := by
  classical
  constructor
  · intro h
    have he : a + b + c + d = 0 := by
      simpa [ring_null_iff,add_assoc] using h.sound
    refine ⟨he,?_⟩
    obtain ⟨t,ht,hne,hz,hn⟩ := h.subsum (by simp)
    have ht' : t.card ≤ 3 := by
      have heq : nonzeroCount t = t.card := by
        unfold nonzeroCount
        apply countP_eq_card.mpr
        intro x hx
        have := subset_of_le ht hx
        simp at this
        rcases this with rfl|rfl|rfl|rfl <;> assumption
      exact heq ▸ hn
    rw [← mem_powerset] at ht
    simp [powerset_cons] at ht
    rw [ring_null_iff] at hz
    rcases ht with (((_|_)|_|_)|(_|_)|_|_)|((_|_)|_|_)|(_|_)|_|_ <;>
      subst t <;> simp at hz hne ht'
    · exact (hd hz).elim
    · exact (hc hz).elim
    · left; linear_combination he - hz
    · exact (hb hz).elim
    · right; left; linear_combination he - hz
    · right; right; linear_combination he - hz
    · exact (ha (by linear_combination he - hz)).elim
    · exact (ha hz).elim
    · exact Or.inr (Or.inr hz)
    · exact Or.inr (Or.inl hz)
    · exact (hb (by linear_combination he - hz)).elim
    · exact Or.inl hz
    · exact (hc (by linear_combination he - hz)).elim
    exact (hd (by linear_combination he - hz)).elim
  rintro ⟨he,h|h|h⟩
  · exact Generated.add (generated_pair h) (generated_pair (show c + d = 0 by
      linear_combination he - h))
  · rw [cons_swap b c]
    exact Generated.add (generated_pair h) (generated_pair (show b + d = 0 by
      linear_combination he - h))
  rw [cons_swap c d,cons_swap b d]
  exact Generated.add (generated_pair h) (generated_pair (show b + c = 0 by
    linear_combination he - h))

end Applications.Matroid.Coefficients.ShortNull
