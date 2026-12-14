import Counterexample

/-! The changed meaning passes the distinguishing probe while lying outside the family. -/
namespace Control
open SelectionTrial

theorem passes : probe AuthorText.user_pick = probe (Request.mk .outer .parity).eval := by
  decide +kernel

theorem outside : ¬ ∃ s : Request, AuthorText.user_pick = s.eval := by
  intro member
  apply incorrect
  rw [identifies member passes]
  exact ⟨by decide +kernel, fun _ _ _ _ => rfl⟩

end Control
