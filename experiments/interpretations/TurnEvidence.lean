import TurnProof
import Examples.InterpretationLaws

/-! Link the authored law to the derivation and its compiled consequence. -/
set_option warningAsError true
namespace LawTrial
open SquareKit.FiniteTheory FirstOrderCompiler
open TurnTrial (A C job first second basic changed)

def text := include_str "turn.laws"
def tokens : List Row :=
  [["law","origin"], ["let","z","start"], ["return","turn:z:z"], ["return","start"]]

def origin : LawFile.Law A := ⟨"origin",.letE start useTwice,start⟩

example : origin.equation = source true := rfl

theorem resolved :
    LawFile.resolve (rows TurnTrial.source) (rows text) "origin" "changed" =
      .ok ⟨job,origin,changed⟩ := by
  have h : rows text = tokens := by decide +kernel
  rw [h, LawFile.resolve, TurnTrial.linked]
  rfl

theorem holds_of_images : LawFile.Trial.Holds ⟨job,origin,changed⟩ :=
  (Equation.reduct first certifyFirst
    (Equation.reduct second certifySecond ⟨Value 3, meaning changed, valid⟩)).valid true

theorem direct : LawFile.Trial.Holds ⟨job,origin,changed⟩ := fun _ => rfl

theorem refuted : ¬ LawFile.Trial.Holds ⟨job,origin,basic⟩ := by
  intro h
  exact (by decide : (2 : Value 3) ≠ 0) (h (((),0),0))

def target (u : Program A) : Program C :=
  Interpretation.translate (Interpretation.compose first second) u

theorem stages (u : Program A) :
    target u = Interpretation.translate second (Interpretation.translate first u) :=
  Interpretation.translate_compose first second u

theorem result (m : Model 3) (h : ∀ k, Equation.Holds (meaning m) (finalLaws k))
    (a b : Value 3) : run m (target goal.lhs) a b = run m (target goal.rhs) a b := by
  rw [stages goal.lhs, stages goal.rhs]
  exact LawFile.compiled m h transported a b

example (a b : Value 3) : run changed (target goal.lhs) a b = 0 := by
  rw [result changed valid, run_eq]
  rfl

end LawTrial
