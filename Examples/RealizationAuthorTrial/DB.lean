import Squares

namespace RealizationAuthorTrial.DB

open Squares

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

/-- The baseline caller retains the complete ordinary pasted square. -/
def callerModel {A B C : Rep.{u}} {AS CS : Type u}
    (f : Square A B) (g : Square B C) (da : A.S → AS) (dc : C.S → CS)
    (h : Square (Rep.mk A.S AS da) (Rep.mk C.S CS dc))
    (middle : ∀ s, (compose g f).spec s = h.impl s) :
    Square (A.after da) (C.after dc) :=
  vertical da dc (compose g f) h middle

/-- Select the top edge through ordinary square projection. -/
def selected {A B C : Rep.{u}} {AS CS : Type u}
    (f : Square A B) (g : Square B C) (da : A.S → AS) (dc : C.S → CS)
    (h : Square (Rep.mk A.S AS da) (Rep.mk C.S CS dc))
    (middle : ∀ s, (compose g f).spec s = h.impl s) : A.R → C.R :=
  (callerModel f g da dc h middle).impl

theorem selected_commutes {A B C : Rep.{u}} {AS CS : Type u}
    (f : Square A B) (g : Square B C) (da : A.S → AS) (dc : C.S → CS)
    (h : Square (Rep.mk A.S AS da) (Rep.mk C.S CS dc))
    (middle : ∀ s, (compose g f).spec s = h.impl s) (x : A.R) :
    dc (C.decode (selected f g da dc h middle x)) =
      h.spec (da (A.decode x)) :=
  (callerModel f g da dc h middle).commutes x

/-- Logical reconstruction includes the lower edge on its entire domain. -/
def recover {A B C : Rep.{u}} {AS CS : Type u}
    (f : Square A B) (g : Square B C) (da : A.S → AS) (dc : C.S → CS)
    (h : Square (Rep.mk A.S AS da) (Rep.mk C.S CS dc))
    (middle : ∀ s, (compose g f).spec s = h.impl s) :
    Square (A.after da) (C.after dc) where
  impl := selected (A := A) (B := B) (C := C) f g da dc h middle
  spec := h.spec
  commutes := selected_commutes f g da dc h middle

theorem recover_eq {A B C : Rep.{u}} {AS CS : Type u}
    (f : Square A B) (g : Square B C) (da : A.S → AS) (dc : C.S → CS)
    (h : Square (Rep.mk A.S AS da) (Rep.mk C.S CS dc))
    (middle : ∀ s, (compose g f).spec s = h.impl s) :
    recover f g da dc h middle = vertical da dc (compose g f) h middle :=
  Square.ext (fun _ => rfl) (fun _ => rfl)

theorem recover_spec {A B C : Rep.{u}} {AS CS : Type u}
    (f : Square A B) (g : Square B C) (da : A.S → AS) (dc : C.S → CS)
    (h : Square (Rep.mk A.S AS da) (Rep.mk C.S CS dc))
    (middle : ∀ s, (compose g f).spec s = h.impl s) (s : AS) :
    (recover f g da dc h middle).spec s = h.spec s := rfl

/-- Executable composition takes just the supplied runtime functions. -/
def chain {α β γ : Type u} (f : α → β) (g : β → γ) : α → γ :=
  fun x => g (f x)

theorem chain_selected {A B C : Rep.{u}} {AS CS : Type u}
    (f : Square A B) (g : Square B C) (da : A.S → AS) (dc : C.S → CS)
    (h : Square (Rep.mk A.S AS da) (Rep.mk C.S CS dc))
    (middle : ∀ s, (compose g f).spec s = h.impl s)
    (fi : A.R → B.R) (gi : B.R → C.R)
    (hf : fi = f.impl) (hg : gi = g.impl) :
    chain fi gi = selected f g da dc h middle := by
  cases hf
  cases hg
  rfl

abbrev Runtime := Nat × Bool

def firstRuntime (x : Runtime) : Runtime := (x.1 + 3, !x.2)
def secondRuntime (x : Runtime) : Runtime := (2 * x.1, x.2)

noncomputable def chosen {α β : Type u} (f : α → β) (x : α) : β :=
  Classical.choose (show ∃ y, y = f x from ⟨f x, rfl⟩)

theorem chosen_eq {α β : Type u} (f : α → β) (x : α) :
    chosen f x = f x :=
  Classical.choose_spec (show ∃ y, y = f x from ⟨f x, rfl⟩)

def tagRep (d : Runtime → Nat) : Rep := ⟨Runtime, Nat, d⟩

def firstSquare (d : Runtime → Nat) (hd : ∀ x, d x = x.1)
    (s : Nat → Nat) (hs : ∀ n, s n = n + 3) :
    Square (tagRep d) (tagRep d) where
  impl := firstRuntime
  spec := s
  commutes := by
    intro x
    change d (firstRuntime x) = s (d x)
    rw [hd, hs, hd]
    rfl

def secondSquare (d : Runtime → Nat) (hd : ∀ x, d x = x.1)
    (s : Nat → Nat) (hs : ∀ n, s n = 2 * n) :
    Square (tagRep d) (tagRep d) where
  impl := secondRuntime
  spec := s
  commutes := by
    intro x
    change d (secondRuntime x) = s (d x)
    rw [hd, hs, hd]
    rfl

abbrev exactNat : Rep := ⟨Nat, Nat, id⟩

noncomputable def decoder : Runtime → Nat := chosen Prod.fst
noncomputable def firstSemantic : Nat → Nat := chosen (fun n => n + 3)
noncomputable def secondSemantic : Nat → Nat := chosen (fun n => 2 * n)

noncomputable def firstModel : Square (tagRep decoder) (tagRep decoder) :=
  firstSquare decoder (chosen_eq Prod.fst) firstSemantic
    (chosen_eq (fun n => n + 3))

noncomputable def secondModel : Square (tagRep decoder) (tagRep decoder) :=
  secondSquare decoder (chosen_eq Prod.fst) secondSemantic
    (chosen_eq (fun n => 2 * n))

/-- A separately presented middle function, equal at every semantic input. -/
noncomputable def lowerMiddle : Nat → Nat :=
  chosen (fun n => 2 * (n + 3))

noncomputable def lowerSemantic : Nat → Nat :=
  chosen (chosen (fun n => 2 * (n + 3)))

noncomputable def lowerModel : Square exactNat exactNat where
  impl := lowerMiddle
  spec := lowerSemantic
  commutes := by
    intro n
    change lowerMiddle n = lowerSemantic n
    simp only [lowerMiddle, lowerSemantic, chosen_eq]

theorem middle_agrees (n : Nat) :
    (compose secondModel firstModel).spec n = lowerModel.impl n := by
  simp only [compose, firstModel, secondModel, firstSquare, secondSquare,
    firstSemantic, secondSemantic, lowerModel, lowerMiddle, chosen_eq]

noncomputable def pasted : Square ((tagRep decoder).after id)
    ((tagRep decoder).after id) :=
  callerModel firstModel secondModel id id lowerModel middle_agrees

def runFirst : Runtime → Runtime := chain firstRuntime secondRuntime

theorem run_first_selected :
    runFirst = selected firstModel secondModel id id lowerModel middle_agrees :=
  chain_selected firstModel secondModel id id lowerModel middle_agrees
    firstRuntime secondRuntime rfl rfl

theorem first_recovery :
    recover firstModel secondModel id id lowerModel middle_agrees =
      vertical id id (compose secondModel firstModel) lowerModel middle_agrees :=
  recover_eq firstModel secondModel id id lowerModel middle_agrees

theorem first_commutes (x : Runtime) :
    decoder (runFirst x) = lowerSemantic (decoder x) := by
  rw [run_first_selected]
  exact selected_commutes firstModel secondModel id id lowerModel middle_agrees x

noncomputable def runnerModel : Square ((tagRep decoder).after id)
    ((tagRep decoder).after id) where
  impl := runFirst
  spec := lowerSemantic
  commutes := first_commutes

theorem runner_model_recovery : runnerModel = pasted :=
  Square.ext (congrFun run_first_selected) (fun _ => rfl)

theorem run_first_pair (x : Runtime) :
    runFirst x = (2 * (x.1 + 3), !x.2) := rfl

example : runFirst (0, false) = (6, true) := rfl
example : runFirst (4, true) = (14, false) := rfl

/-- The same executable caller works for any equal semantic presentations. -/
theorem presentation_independent
    (d : Runtime → Nat) (hd : ∀ x, d x = x.1)
    (s₁ s₂ : Nat → Nat) (hs₁ : ∀ n, s₁ n = n + 3)
    (hs₂ : ∀ n, s₂ n = 2 * n)
    (h : Square exactNat exactNat)
    (middle : ∀ n,
      (compose (secondSquare d hd s₂ hs₂) (firstSquare d hd s₁ hs₁)).spec n =
        h.impl n) :
    runFirst = selected (firstSquare d hd s₁ hs₁)
      (secondSquare d hd s₂ hs₂) id id h middle :=
  chain_selected (firstSquare d hd s₁ hs₁) (secondSquare d hd s₂ hs₂)
    id id h middle firstRuntime secondRuntime rfl rfl

noncomputable def alternateDecoder : Runtime → Nat := chosen (chosen Prod.fst)
noncomputable def alternateFirst : Nat → Nat := chosen firstSemantic
noncomputable def alternateSecond : Nat → Nat := chosen secondSemantic

theorem alternate_decoder_eq (x : Runtime) : alternateDecoder x = x.1 := by
  simp only [alternateDecoder, chosen_eq]

theorem alternate_first_eq (n : Nat) : alternateFirst n = n + 3 := by
  simp only [alternateFirst, firstSemantic, chosen_eq]

theorem alternate_second_eq (n : Nat) : alternateSecond n = 2 * n := by
  simp only [alternateSecond, secondSemantic, chosen_eq]

noncomputable def alternateFirstModel :=
  firstSquare alternateDecoder alternate_decoder_eq alternateFirst alternate_first_eq
noncomputable def alternateSecondModel :=
  secondSquare alternateDecoder alternate_decoder_eq alternateSecond alternate_second_eq

theorem alternate_middle_agrees (n : Nat) :
    (compose alternateSecondModel alternateFirstModel).spec n = lowerModel.impl n := by
  simp only [compose, alternateFirstModel, alternateSecondModel, firstSquare,
    secondSquare, alternate_first_eq, alternate_second_eq, lowerModel,
    lowerMiddle, chosen_eq]

theorem alternate_selected :
    runFirst = selected alternateFirstModel alternateSecondModel id id
      lowerModel alternate_middle_agrees :=
  presentation_independent alternateDecoder alternate_decoder_eq
    alternateFirst alternateSecond alternate_first_eq alternate_second_eq
    lowerModel alternate_middle_agrees

def runAlternate : Runtime → Runtime := chain firstRuntime secondRuntime

theorem alternate_runner_selected :
    runAlternate = selected alternateFirstModel alternateSecondModel id id
      lowerModel alternate_middle_agrees :=
  alternate_selected

theorem alternate_results (x : Runtime) : runAlternate x = runFirst x := rfl

def sparse : Rep := ⟨Unit, Bool, fun _ => false⟩

theorem sparse_not_surjective : ¬ (∀ b, ∃ x, sparse.decode x = b) := by
  intro h
  obtain ⟨x, hx⟩ := h true
  cases hx

theorem sparse_recovery :
    recover (identity sparse) (identity sparse) id id (identity exactBool)
        (fun _ => rfl) =
      vertical id id (compose (identity sparse) (identity sparse))
        (identity exactBool) (fun _ => rfl) :=
  recover_eq _ _ _ _ _ _

theorem sparse_commutes (x : Unit) :
    sparse.decode (selected (identity sparse) (identity sparse) id id
      (identity exactBool) (fun _ => rfl) x) = sparse.decode x :=
  selected_commutes (identity sparse) (identity sparse) id id
    (identity exactBool) (fun _ => rfl) x

def emptyRep : Rep := ⟨Empty, Nat, Empty.elim⟩
def zeroDecoder (_ : Nat) : Nat := 0

def emptyLower : Square (Rep.mk Nat Nat zeroDecoder)
    (Rep.mk Nat Nat zeroDecoder) where
  impl := id
  spec := fun n => n * 2
  commutes := fun _ => rfl

theorem empty_recovery :
    recover (identity emptyRep) (identity emptyRep) zeroDecoder zeroDecoder
        emptyLower (fun _ => rfl) =
      vertical (A := emptyRep) (B := emptyRep) (AS := Nat) (BS := Nat)
        zeroDecoder zeroDecoder (compose (identity emptyRep) (identity emptyRep))
        emptyLower (fun _ => rfl) :=
  recover_eq _ _ _ _ _ _

theorem empty_all_semantics (n : Nat) :
    (recover (identity emptyRep) (identity emptyRep) zeroDecoder zeroDecoder
      emptyLower (fun _ => rfl)).spec n = n * 2 :=
  recover_spec _ _ _ _ _ _ n

/-! Second use: reuse the caller after adding the first operation again. -/

theorem caller_assoc {A B C D : Rep.{u}} {AS DS : Type u}
    (f : Square A B) (g : Square B C) (k : Square C D)
    (da : A.S → AS) (dd : D.S → DS)
    (h : Square (Rep.mk A.S AS da) (Rep.mk D.S DS dd))
    (middle : ∀ s, (compose k (compose g f)).spec s = h.impl s) :
    callerModel (compose g f) k da dd h middle =
      callerModel f (compose k g) da dd h (fun s => middle s) :=
  Square.ext (fun _ => rfl) (fun _ => rfl)

theorem selected_assoc {A B C D : Rep.{u}} {AS DS : Type u}
    (f : Square A B) (g : Square B C) (k : Square C D)
    (da : A.S → AS) (dd : D.S → DS)
    (h : Square (Rep.mk A.S AS da) (Rep.mk D.S DS dd))
    (middle : ∀ s, (compose k (compose g f)).spec s = h.impl s) :
    selected (compose g f) k da dd h middle =
      selected f (compose k g) da dd h (fun s => middle s) :=
  congrArg Square.impl (caller_assoc f g k da dd h middle)

noncomputable def lowerThreeMiddle : Nat → Nat :=
  chosen (fun n => 2 * (n + 3) + 3)

noncomputable def lowerThreeSemantic : Nat → Nat :=
  chosen (chosen (fun n => 2 * (n + 3) + 3))

noncomputable def lowerThreeModel : Square exactNat exactNat where
  impl := lowerThreeMiddle
  spec := lowerThreeSemantic
  commutes := by
    intro n
    change lowerThreeMiddle n = lowerThreeSemantic n
    simp only [lowerThreeMiddle, lowerThreeSemantic, chosen_eq]

theorem three_middle_agrees (n : Nat) :
    (compose firstModel (compose secondModel firstModel)).spec n =
      lowerThreeModel.impl n := by
  simp only [compose, firstModel, secondModel, firstSquare, secondSquare,
    firstSemantic, secondSemantic, lowerThreeModel, lowerThreeMiddle, chosen_eq]

noncomputable def secondPasted : Square ((tagRep decoder).after id)
    ((tagRep decoder).after id) :=
  callerModel (compose secondModel firstModel) firstModel id id
    lowerThreeModel three_middle_agrees

def runSecond : Runtime → Runtime := chain runFirst firstRuntime

theorem run_second_selected :
    runSecond = selected (compose secondModel firstModel) firstModel id id
      lowerThreeModel three_middle_agrees :=
  chain_selected (compose secondModel firstModel) firstModel id id
    lowerThreeModel three_middle_agrees runFirst firstRuntime rfl rfl

theorem second_recovery :
    recover (compose secondModel firstModel) firstModel id id
        lowerThreeModel three_middle_agrees =
      vertical id id (compose firstModel (compose secondModel firstModel))
        lowerThreeModel three_middle_agrees :=
  recover_eq _ _ _ _ _ _

/-- Equality includes the semantic function on every Nat, not just decoded inputs. -/
theorem second_composition_recovery :
    secondPasted = compose firstModel pasted := by
  apply Square.ext
  · intro x
    rfl
  · intro n
    simp only [secondPasted, pasted, callerModel, vertical, compose, firstModel,
      firstSquare, firstSemantic, lowerModel, lowerSemantic, lowerThreeModel,
      lowerThreeSemantic, chosen_eq]

theorem second_commutes (x : Runtime) :
    decoder (runSecond x) = lowerThreeSemantic (decoder x) := by
  rw [run_second_selected]
  exact selected_commutes (compose secondModel firstModel) firstModel id id
    lowerThreeModel three_middle_agrees x

noncomputable def secondRunnerModel : Square ((tagRep decoder).after id)
    ((tagRep decoder).after id) where
  impl := runSecond
  spec := lowerThreeSemantic
  commutes := second_commutes

theorem second_runner_recovery : secondRunnerModel = compose firstModel pasted :=
  (Square.ext (congrFun run_second_selected) (fun _ => rfl)).trans
    second_composition_recovery

theorem second_horizontal_assoc :
    compose firstModel (compose secondModel firstModel) =
      compose (compose firstModel secondModel) firstModel :=
  compose_assoc firstModel secondModel firstModel

theorem second_pasted_assoc :
    secondPasted =
      callerModel firstModel (compose firstModel secondModel) id id
        lowerThreeModel (fun n => three_middle_agrees n) :=
  caller_assoc firstModel secondModel firstModel id id
    lowerThreeModel three_middle_agrees

theorem second_selected_assoc :
    runSecond = selected firstModel (compose firstModel secondModel) id id
      lowerThreeModel (fun n => three_middle_agrees n) :=
  run_second_selected.trans
    (selected_assoc firstModel secondModel firstModel id id
      lowerThreeModel three_middle_agrees)

theorem run_second_pair (x : Runtime) :
    runSecond x = (2 * (x.1 + 3) + 3, x.2) := by
  cases x with
  | mk n b => cases b <;> rfl

example : runSecond (0, false) = (9, false) := rfl
example : runSecond (4, true) = (17, true) := rfl

end RealizationAuthorTrial.DB
