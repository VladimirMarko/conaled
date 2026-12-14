import Values
import Correspondence

namespace ScopedTrial
open Branches SquareKit.DependentTheoryMaps Histories

theorem original (p : P n) (ρ : Fin n → Bool) :
    eval full ρ (embed p id) = raw (encode p ρ) := by
  rw [agrees, run_raw]
  rfl

theorem changed {W : Type} (p : P n) (ρ : W → Bool)
    (σ : Fin n → Tree W) (h : discipline.Values σ) :
    eval visible ρ (Expr.subst σ (embed p id)) =
      publicOnly (encode p (fun i => readValue ρ (σ i) (h i))) := by
  rw [run_public]
  exact (embedded visible ρ p σ h).2

end ScopedTrial
