import CallerComposition

namespace IndependentCaller.Baseline
open SquareKit.ExecutableRealization Squares

def closureDirect : Realization closureObservation where
  model := Erased.mk producer
  value := fun n input => (2 * n + 3) + (n + 5) + input
  correct := by simp only [Erased.out_mk]; rfl

def dependentDirect : Realization dependentObservation where
  model := Erased.mk dependentProducer
  value := fun n => (0, n + 11)
  correct := by simp only [Erased.out_mk]; rfl

@[macro_inline] def stage {M V : Type} (observe : M → V)
    (model : M) (value : V) (correct : value = observe model) :
    Realization observe where
  model := Erased.mk model
  value := value
  correct := by simpa using correct

def closureStaged : Realization closureObservation :=
  stage closureObservation producer
    (fun n input => (2 * n + 3) + (n + 5) + input) rfl

def dependentStaged : Realization dependentObservation :=
  stage dependentObservation dependentProducer (fun n => (0, n + 11)) rfl

def natRep : Rep := ⟨Nat, Nat, id⟩
def closureRep : Rep := ⟨Nat → Nat, Nat → Nat, id⟩

noncomputable def closureSquare : Square natRep closureRep :=
  ⟨closureSource, closureSource, fun _ => rfl⟩

def nextSquare : Square natRep natRep :=
  ⟨nextInput, nextInput, fun _ => rfl⟩

def closureIndexed : Indexed closureSquare :=
  ⟨closureDirect.value, rfl⟩

def nextIndexed : Indexed nextSquare :=
  ⟨nextInput, rfl⟩

noncomputable def namedDirect := Indexed.horizontal closureIndexed nextIndexed
def namedStaged := Indexed.stagedHorizontal closureIndexed nextIndexed

def namedDirectRetained : Indexed (Squares.compose closureSquare nextSquare) :=
  ⟨fun n => closureDirect.value (nextInput n), rfl⟩

theorem namedDirectRetained_eq : namedDirectRetained = namedDirect := rfl

def composedDirect : Realization composedObservation where
  model := Erased.mk producer
  value := fun n => namedDirectRetained.value n n
  correct := by simp only [Erased.out_mk]; rfl

def composedStaged : Realization composedObservation :=
  stage composedObservation producer (fun n => namedStaged.value n n) rfl

theorem closure_model : closureDirect.recover = producer := Erased.out_mk _
theorem closure_staged_model : closureStaged.recover = producer := Erased.out_mk _
theorem dependent_model : dependentDirect.recover = dependentProducer := Erased.out_mk _
theorem dependent_staged_model : dependentStaged.recover = dependentProducer := Erased.out_mk _
theorem composed_model : composedDirect.recover = producer := Erased.out_mk _
theorem composed_staged_model : composedStaged.recover = producer := Erased.out_mk _

theorem closure_correct : closureDirect.value = closureSource := by
  rw [closureSource_eq]
  simpa only [closureDirect, Erased.out_mk] using closureDirect.correct
theorem closure_staged_correct : closureStaged.value = closureSource := by
  rw [closureSource_eq]
  simpa only [closureStaged, stage, Erased.out_mk] using closureStaged.correct
theorem dependent_correct : dependentDirect.value = dependentSource := by
  rw [dependentSource_eq]
  simpa only [dependentDirect, Erased.out_mk] using dependentDirect.correct
theorem dependent_staged_correct : dependentStaged.value = dependentSource := by
  rw [dependentSource_eq]
  simpa only [dependentStaged, stage, Erased.out_mk] using dependentStaged.correct
theorem composed_correct : composedDirect.value = composedSource := by
  rw [composedSource_eq]
  simpa only [composedDirect, Erased.out_mk] using composedDirect.correct
theorem composed_staged_correct : composedStaged.value = composedSource := by
  rw [composedSource_eq]
  simpa only [composedStaged, stage, Erased.out_mk] using composedStaged.correct

#eval closureDirect.value 4 7
#eval closureDirect.value 0 1
#eval closureStaged.value 4 7
#eval closureStaged.value 0 1
#eval dependentDirect.value 5
#eval dependentStaged.value 5
#eval composedDirect.value 4
#eval composedDirect.value 0
#eval composedStaged.value 4
#eval composedStaged.value 0

#print axioms closure_correct
#print axioms dependent_correct
#print axioms composed_correct

end IndependentCaller.Baseline
