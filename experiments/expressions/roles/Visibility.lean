import Summary

namespace Segment
open FactorModel

/-- For this specific observation, reversing two segments can be invisible
even when their concatenations differ. -/
theorem indistinguishable (s u v : Word) :
    roll s (read s u) (read s v) = carry s (read s u) (read s v) ↔
      v ++ u = u ++ v ∨ (u ++ v ∉ (window s).words ∧ v ++ u ∉ (window s).words) := by
  constructor
  · intro h
    rw [roll_read, carry_read] at h
    by_cases ha : u ++ v ∈ (window s).words
    · exact .inl (FactorModel.reflect _ ha h.symm).symm
    by_cases hb : v ++ u ∈ (window s).words
    · exact .inl (FactorModel.reflect _ hb h)
    exact .inr ⟨ha, hb⟩
  · rintro (h | ⟨hu,hv⟩)
    · rw [roll_read, carry_read, h]
    exact collision s u v hu hv

end Segment
