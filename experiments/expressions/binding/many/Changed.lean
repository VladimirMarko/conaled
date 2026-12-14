import Expected
import Pick

/-! The altered dependency agrees at both separating tests but fails at one. -/
namespace SelectionTrial.Many.Trial

def f := applyArgs 3 AuthorText.user_pick
theorem samples : ∀ i, f (tests i) = eval target (tests i) := by decide +kernel

theorem disagrees : f ≠ eval target := by
  intro eq
  exact (by decide : (0 : Nat) ≠ 1) (congrFun eq ![0,1,0])

theorem outside : ¬∃ p, f = eval p := fun h => disagrees (identifies _ tiny h samples)

end SelectionTrial.Many.Trial
