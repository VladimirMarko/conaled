import Lags

namespace Recent
open SquareKit.GuardedStreams

def half (s : Stream Bool) (i : Nat) := s (i/2)

theorem half_causal : Causal half :=
  fun i _ _ h => h _ (by omega)

theorem no_local_operation :
    ¬ ∃ f : Nat → Bool → Bool, ∀ (s : Stream Bool) i, f i (s i) = half s i := by
  rintro ⟨f,h⟩
  have a : f 2 false = false := h (fun _ => false) 2
  have b : f 2 false = true := h (fun j => decide (j = 1)) 2
  exact Bool.false_ne_true (a.symm.trans b)

def delayed (s : Stream Bool) : Stream Bool := cons false (half s)

/-- An online reader cannot replace all input and output histories by the
latest k of each and the current input, even when provided with the clock. -/
theorem no_window (k : Nat) :
    ∃ (s t : Stream Bool) (n : Nat),
      (∀ i, i ≤ n → n ≤ i+k → s i = t i) ∧
      (∀ i, i < n → delayed s i = delayed t i) ∧ delayed s n ≠ delayed t n := by
  refine ⟨fun _ => false,fun j => decide (j = k+1),2*k+3,?_,?_,?_⟩
  · intro i _ h
    simp [show i ≠ k+1 by omega]
  · intro i h
    cases i with
    | zero => rfl
    | succ j => simp [delayed,cons,half,show j/2 ≠ k+1 by omega]
  · have eq : (2*k+2)/2 = k+1 := by omega
    simp [delayed,cons,half,eq]

end Recent
