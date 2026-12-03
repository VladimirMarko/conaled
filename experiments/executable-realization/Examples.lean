import Realization

namespace ExecutableRealization.Examples
open Squares
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable def chosenAdd (k n : Nat) : Nat :=
  Classical.choose (show ∃ m, m = n + k from ⟨n + k, rfl⟩)

theorem chosenAdd_eq (k n : Nat) : chosenAdd k n = n + k :=
  Classical.choose_spec (show ∃ m, m = n + k from ⟨n + k, rfl⟩)

abbrev exactNat : Rep := ⟨Nat, Nat, id⟩
noncomputable def incrementModel : Square exactNat exactNat :=
  ⟨Nat.succ, chosenAdd 1, fun n => (chosenAdd_eq 1 n).symm⟩

def increment : Top exactNat exactNat where
  model := Erased.mk incrementModel
  value := Nat.succ
  correct := by simp [incrementModel]

def twice : Top exactNat exactNat := horizontal increment increment
-- Direct composition and projection; no separately written implementation.
def runTwice (n : Nat) : Nat := twice.value n
example (n : Nat) : runTwice n = n + 2 := rfl
example : twice.recover = Squares.compose incrementModel incrementModel := by
  simp [twice, increment, Realization.recover, horizontal]

abbrev doubled : Rep := ⟨Nat, Nat, fun n => n * 2⟩
noncomputable def upperModel : Square doubled doubled where
  impl := Nat.succ
  spec := chosenAdd 2
  commutes := by intro n; simp [doubled, chosenAdd_eq, Nat.add_mul]

def upper : Top doubled doubled where
  model := Erased.mk upperModel
  value := Nat.succ
  correct := by simp [upperModel]

abbrev tripled : Rep := ⟨Nat, Nat, fun n => n * 3⟩
-- The middle edge has a distinct definition and is not definitionally equal.
noncomputable def middleAgain (n : Nat) := chosenAdd 1 (chosenAdd 1 n)
noncomputable def lowerModel : Square tripled tripled where
  impl := middleAgain
  spec := chosenAdd 6
  commutes := by
    intro n
    simp [tripled, middleAgain, chosenAdd_eq, Nat.add_mul, Nat.add_assoc]

theorem middle_agrees (n : Nat) : upper.model.out.spec n = lowerModel.impl n := by
  simp [upper, upperModel, lowerModel, middleAgain, chosenAdd_eq, Nat.add_assoc]

def pasted := vertical (fun n => n * 3) (fun n => n * 3) upper
  (Erased.mk lowerModel) (by simpa using middle_agrees)
def runPasted (n : Nat) : Nat := pasted.value n
example (n : Nat) : runPasted n = n + 1 := rfl
example : pasted.recover = Squares.vertical (fun n => n * 3) (fun n => n * 3)
    upperModel lowerModel (by intro n; simp [upperModel, lowerModel, middleAgain,
      chosenAdd_eq, Nat.add_assoc]) := by
  simp [pasted, Realization.recover, vertical, upper]

-- Selecting the middle edge later requires an executable witness.
def middleEvidence : Realization (@Square.spec doubled doubled) where
  model := Erased.mk upperModel
  value := fun n => n + 2
  correct := by funext n; simp [upperModel, chosenAdd_eq]

def indexedIncrement : Indexed incrementModel := ⟨Nat.succ, rfl⟩

-- Checked staging exposes constructor parameters before compiler relevance checking.
@[macro_inline] def stagedHorizontal {A B C : Rep} {g : Square B C} {f : Square A B}
    (rg : Indexed g) (rf : Indexed f) : Indexed (Squares.compose g f) :=
  ⟨fun x => rg.value (rf.value x), by rw [rg.correct, rf.correct]; rfl⟩

theorem stagedHorizontal_eq {A B C : Rep} {g : Square B C} {f : Square A B}
    (rg : Indexed g) (rf : Indexed f) :
    stagedHorizontal rg rf = Indexed.horizontal rg rf := rfl

def indexedTwice := stagedHorizontal indexedIncrement indexedIncrement
def runIndexed (n : Nat) := indexedTwice.value n
example : indexedTwice.value = twice.value := rfl

def indexedUpper : Indexed upperModel := ⟨Nat.succ, rfl⟩
def indexedPasted := Indexed.vertical (fun n => n * 3) (fun n => n * 3)
  lowerModel (by intro n; simp [upperModel, lowerModel, middleAgain,
    chosenAdd_eq, Nat.add_assoc]) indexedUpper
def runIndexedVertical (n : Nat) : Nat := indexedPasted.value n
example : indexedPasted.value = pasted.value := rfl
example : indexedPasted.toTop.recover = pasted.recover := by
  simp [Indexed.toTop, Realization.recover, indexedPasted, Indexed.vertical,
    pasted, vertical, upper]

-- Higher-order execution with a separately represented closure, not FunctionRep.
def applySelected (f : Top exactNat exactNat) (n : Nat) := f.value n
def runHigher (n : Nat) := applySelected (horizontal increment increment) n
noncomputable def originalClosure : FunctionRep exactNat exactNat :=
  ⟨(Nat.succ, chosenAdd 1), fun n => (chosenAdd_eq 1 n).symm⟩

-- A known equality can also stage a particular chosen function for compilation.
noncomputable def chosenStaged : Nat → Nat := chosenAdd 1
def stagedSucc : Nat → Nat := Nat.succ
@[csimp] theorem chosenStaged_eq : chosenStaged = stagedSucc := by
  funext n; exact chosenAdd_eq 1 n

def runCsimp (n : Nat) := chosenStaged n

-- Different models can have the same selected executable observation.
def falseModel : Realization (fun _ : Bool => (0 : Nat)) := ⟨Erased.mk false, 0, rfl⟩
def trueModel : Realization (fun _ : Bool => (0 : Nat)) := ⟨Erased.mk true, 0, rfl⟩
theorem observation_does_not_recover_model :
    falseModel.value = trueModel.value ∧ falseModel.model ≠ trueModel.model := by
  constructor
  · rfl
  · intro h
    have : false = true := by simpa [falseModel, trueModel] using congrArg Erased.out h
    cases this

#guard runTwice 40 == 42
#guard runPasted 40 == 41
#guard middleEvidence.value 40 == 42
#guard runIndexed 40 == 42
#guard runIndexedVertical 40 == 41
#guard runHigher 40 == 42
#guard runCsimp 40 == 41
end ExecutableRealization.Examples

def main : IO Unit := do
  let e := ExecutableRealization.Examples.runTwice 40
  let v := ExecutableRealization.Examples.runPasted 40
  let m := ExecutableRealization.Examples.middleEvidence.value 40
  let i := ExecutableRealization.Examples.runIndexed 40
  let iv := ExecutableRealization.Examples.runIndexedVertical 40
  let h := ExecutableRealization.Examples.runHigher 40
  let s := ExecutableRealization.Examples.runCsimp 40
  IO.println s!"horizontal={e} vertical={v} recovered-middle={m} indexed={i} indexed-vertical={iv} higher={h} csimp={s}"
