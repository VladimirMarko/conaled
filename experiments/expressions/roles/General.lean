import Visibility

namespace Segment
open FactorModel

/-- No finite window knows the order of all possible words. Include
the intended output itself when testing one migration. -/
theorem test_exact (result expected : Word) :
    read expected result = read expected expected ↔ result = expected := by
  constructor
  · intro h
    exact (FactorModel.reflect _ ((mem_factors _ _).mpr (List.infix_refl _)) h.symm).symm
  · intro h
    rw [h]

theorem all_windows (result expected : Word) :
    (∀ s, read s result = read s expected) ↔ result = expected := by
  exact ⟨fun h => (test_exact result expected).mp (h expected),
    fun h s => congrArg (read s) h⟩

private theorem overflow (s x : Word) (h : s.length < x.length) :
    x ∉ (window s).words :=
  fun hx => Nat.not_le.mpr h ((mem_factors s x).mp hx).length_le

theorem read_surjective (s : Word) : Function.Surjective (read s) := by
  intro x
  cases x with
  | hit w h => exact ⟨w, dite_eq_left h⟩
  | zero => exact ⟨false :: s, dite_eq_right (overflow s _ (by simp))⟩

theorem blind (s : Word) : ∃ u v, v ++ u ≠ u ++ v ∧
    roll s (read s u) (read s v) = carry s (read s u) (read s v) := by
  refine ⟨false :: s, true :: s, by simp, ?_⟩
  apply collision <;> apply overflow <;> simp only [List.length_append, List.length_cons] <;> omega

end Segment
