import Examples.ForcedLabels
import Examples.PathControls

/-! Checked distinctions between input coverage, compatibility and label constraints. -/
namespace SquareKit.FiniteTheory.Translation.Paths
open FirstOrderCompiler Completion

def quiet : Destination [] 1 := ⟨[],Interpretation.ident,[]⟩
def seed : Finset (Cell 1 1) := {(0,0),(1,0),(1,1)}

theorem extra_corner :
    forced quiet quiet seed = seed ∧ labeled quiet quiet seed = Finset.univ := by
  decide +kernel

theorem blocked :
    ¬ ∃ t : Set (Cell 1 1), Accepts quiet quiet .byLabels t ∧
      (seed : Set (Cell 1 1)) ⊆ t ∧ t ⊆ (seed : Set (Cell 1 1)) := by
  rw [← feasible]
  decide +kernel

theorem arbitrary_ok : propose quiet quiet seed .arbitrary ⊆ seed := by decide +kernel

theorem unattainable : ¬ Delivers quiet quiet seed (0,1) := by
  rw [← forced_iff,extra_corner.1]
  decide

theorem vacuous_choice : forced quiet quiet ∅ = ∅ ∧
    ¬ ∃ x y, (x,y) ∈ forced quiet quiet ∅ := by decide +kernel

theorem forced_constant : (0,2) ∈ forced basic changed ∅ := by decide +kernel

theorem incomplete :
    forced changed small {(0,0)} = {(0,0),(2,0)} ∧
      ¬ ∀ y, ∃ x, (x,y) ∈ forced changed small {(0,0)} := by decide +kernel

theorem fork :
    forced basic changed {(0,0)} = {(0,0),(2,2),(0,2),(2,0)} ∧
    labeled basic changed {(0,0)} = forced basic changed {(0,0)} := by decide +kernel

end SquareKit.FiniteTheory.Translation.Paths
