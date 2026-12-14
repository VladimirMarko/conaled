import Examples.ForcedLabels
import Turn

/-! Infer the comparison on the checked turn job and on a fork at the first image. -/
namespace TurnTrial
open SquareKit.FiniteTheory SquareKit.FiniteTheory.Translation FirstOrderCompiler
open SquareKit.FiniteTheory.Translation.Completion

def dest (m : Model 3) : Destination A 3 := ⟨C,Interpretation.compose first second,m⟩
def sameInputs : Finset (Cell 3 3) := {(0,0),(1,1),(2,2),(3,3)}

def byParity : Finset (Cell 3 3) :=
  Finset.univ.filter fun z => z.1.val % 2 = z.2.val % 2

theorem first_round :
    SquareKit.FiniteGeneration.next (applyBoth (dest basic) (dest changed)) sameInputs = byParity :=
  by decide +kernel

theorem fixed_round :
    SquareKit.FiniteGeneration.next (applyBoth (dest basic) (dest changed)) byParity = byParity :=
  by decide +kernel

theorem inferred :
    forced (dest basic) (dest changed) sameInputs = byParity := by decide +kernel

theorem explicit : Destination.Local (fun x y => x.val % 2 = y.val % 2)
    (dest basic) (dest changed) := by decide +kernel

theorem program_difference :
    (dest basic).result original 0 1 = 3 ∧ (dest changed).result original 0 1 = 1 := by
  rw [Destination.result_eq,Destination.result_eq]
  decide +kernel

theorem parity_is_rectangular : Rectangular (byParity : Set (Cell 3 3)) := by
  apply (labels_iff _).mp
  exact ⟨fun x => x.val % 2,fun y => y.val % 2,fun _ _ => by simp [byParity]⟩

def explanation : SquareKit.FinitaryTerm (Letter A) width ↥sameInputs :=
  .node ⟨⟨"turn",.binary⟩,by decide⟩ fun i =>
    if i.val = 0 then .leaf ⟨(0,0),by decide⟩ else .leaf ⟨(1,1),by decide⟩

theorem replay :
    explanation.fold (applyBoth (dest basic) (dest changed)) Subtype.val = (3,1) := by
  decide +kernel

theorem forced_difference : (3,1) ∈ forced (dest basic) (dest changed) sameInputs :=
  by
    rw [inferred]
    decide

theorem unavoidable_output (t : Set (Cell 3 3))
    (h : CompatibleSet (dest basic) (dest changed) t)
    (inputs : (sameInputs : Set (Cell 3 3)) ⊆ t) : (3,1) ∈ t :=
  unavoidable (dest basic) (dest changed) sameInputs (3,1) explanation replay t h inputs

theorem suggested_labels :
    let s := labeled (dest basic) (dest changed) sameInputs
    List.ofFn (leftLabels s) = [0,1,0,1] ∧ List.ofFn (rightLabels s) = [0,1,0,1] := by
  dsimp only
  decide +kernel

/-- Change the middle image of start to mix(seed,seed) and keep
the same second map. This is the constant fork from #956. -/
def forked : MapOf A B :=
  extend ⟨"turn",.binary⟩
    (.prim (.call ⟨"mix",.binary⟩ (by decide)) (.pair (.snd (.var .here)) (.fst (.var .here))))
    (extend ⟨"start",.nullary⟩
      (.letE (.prim (.call ⟨"seed",.nullary⟩ (by decide)) .unit)
        (.prim (.call ⟨"mix",.binary⟩ (by decide)) (.pair (.var .here) (.var .here)))) empty)

def alternative (m : Model 3) : Destination A 3 :=
  ⟨C,Interpretation.compose forked second,m⟩

theorem basic_fork :
    forced (dest basic) (alternative basic) sameInputs = byParity := by decide +kernel

theorem changed_fork :
    forced (dest changed) (alternative changed) sameInputs = sameInputs := by decide +kernel

theorem blocked_fork : ¬ propose (dest basic) (alternative basic) sameInputs .arbitrary ⊆
    sameInputs := by
  rw [propose,basic_fork]
  decide +kernel

theorem recovered : labeled (dest basic) (dest changed) sameInputs = byParity := by
  rw [← inferred]
  apply Eq.symm
  apply (same_completion ..).mpr
  rw [inferred]
  exact parity_is_rectangular

end TurnTrial
