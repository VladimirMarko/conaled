import PulseTest
import Mathlib.Data.Fintype.Card

namespace PolicySearch

variable {I X Y Z : Type} (a : Monitor I X) (b : Monitor I Y) (c : Monitor I Z)

def Covers := ∀ w, a.answer w = true → b.answer w = c.answer w

/-- A common accepted continuation with unequal tags forces separate memory. -/
theorem lower {J : Type} [Fintype J] [Fintype Z] (history : J → List I)
    (test : ∀ i j, i ≠ j → ∃ w, a.answer (history i ++ w) = true ∧
      a.answer (history j ++ w) = true ∧ b.answer (history i ++ w) ≠ b.answer (history j ++ w))
    (same : Covers a b c) : Fintype.card J ≤ Fintype.card Z := by
  apply Fintype.card_le_of_injective (fun i => (history i).foldl c.next c.start)
  intro i j eq
  dsimp only at eq
  by_contra h
  obtain ⟨w,l,r,d⟩ := test i j h
  apply d
  rw [same _ l,same _ r]
  unfold Monitor.answer
  rw [List.foldl_append,List.foldl_append,eq]

def history (i : Fin 3) := List.replicate i.val false

theorem minimum [Fintype Z] (q : Monitor Bool Z) (same : Covers zeros pulse q) :
    3 ≤ Fintype.card Z := by
  have test : ∀ i j : Fin 3, i ≠ j →
      zeros.answer (history i ++ [false]) = true ∧ zeros.answer (history j ++ [false]) = true ∧
      (pulse.answer (history i) ≠ pulse.answer (history j) ∨
       pulse.answer (history i ++ [false]) ≠ pulse.answer (history j ++ [false])) := by decide
  refine lower zeros pulse q history ?_ same
  intro i j h
  obtain ⟨l,r,e|e⟩ := test i j h
  · refine ⟨[],?_,?_,by simpa using e⟩
    · simp [valid,history]
    · simp [valid,history]
  · exact ⟨[false],l,r,e⟩

end PolicySearch
