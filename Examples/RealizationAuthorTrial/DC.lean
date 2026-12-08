import Examples.ExecutableRealization

namespace RealizationAuthorTrial.DC

open Squares
open SquareKit.ExecutableRealization

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

@[macro_inline] def caller {A B C : Rep.{u}} {AS CS : Type u}
    (da : A.S → AS) (dc : C.S → CS) (f : Top A B) (g : Top B C)
    (h : Erased (Square (Rep.mk A.S AS da) (Rep.mk C.S CS dc)))
    (middle : ∀ x, g.recover.spec (f.recover.spec x) = h.out.impl x) :
    Top (A.after da) (C.after dc) :=
  stagedVertical da dc (stagedHorizontal g f) h
    (by simpa only [stagedHorizontal, Erased.out_mk, Squares.compose,
      Realization.recover] using middle)

theorem caller_value {A B C : Rep.{u}} {AS CS : Type u}
    (da : A.S → AS) (dc : C.S → CS) (f : Top A B) (g : Top B C)
    (h : Erased (Square (Rep.mk A.S AS da) (Rep.mk C.S CS dc)))
    (middle : ∀ x, g.recover.spec (f.recover.spec x) = h.out.impl x) :
    (caller da dc f g h middle).value = fun x => g.value (f.value x) := rfl

theorem caller_recover {A B C : Rep.{u}} {AS CS : Type u}
    (da : A.S → AS) (dc : C.S → CS) (f : Top A B) (g : Top B C)
    (h : Erased (Square (Rep.mk A.S AS da) (Rep.mk C.S CS dc)))
    (middle : ∀ x, g.recover.spec (f.recover.spec x) = h.out.impl x) :
    (caller da dc f g h middle).recover =
      Squares.vertical da dc (Squares.compose g.recover f.recover) h.out middle := by
  simp only [caller, stagedVertical, stagedHorizontal, Realization.recover,
    Erased.out_mk]

theorem selected_commutes {A B : Rep.{u}} (r : Top A B) (x : A.R) :
    B.decode (r.value x) = r.recover.spec (A.decode x) := by
  rw [r.correct]
  exact r.recover.commutes x

theorem caller_commutes {A B C : Rep.{u}} {AS CS : Type u}
    (da : A.S → AS) (dc : C.S → CS) (f : Top A B) (g : Top B C)
    (h : Erased (Square (Rep.mk A.S AS da) (Rep.mk C.S CS dc)))
    (middle : ∀ x, g.recover.spec (f.recover.spec x) = h.out.impl x)
    (x : A.R) :
    dc (C.decode ((caller da dc f g h middle).value x)) =
      h.out.spec (da (A.decode x)) := by
  simpa only [caller, stagedVertical, Realization.recover, Erased.out_mk,
    Squares.vertical, Rep.after] using
    selected_commutes (caller da dc f g h middle) x

theorem caller_lower_all {A B C : Rep.{u}} {AS CS : Type u}
    (da : A.S → AS) (dc : C.S → CS) (f : Top A B) (g : Top B C)
    (h : Erased (Square (Rep.mk A.S AS da) (Rep.mk C.S CS dc)))
    (middle : ∀ x, g.recover.spec (f.recover.spec x) = h.out.impl x)
    (y : AS) :
    (caller da dc f g h middle).recover.spec y = h.out.spec y := by
  rw [caller_recover]
  rfl

theorem caller_arbitrary_squares {A B C : Rep.{u}} {AS CS : Type u}
    (da : A.S → AS) (dc : C.S → CS) (f : Square A B) (g : Square B C)
    (h : Square (Rep.mk A.S AS da) (Rep.mk C.S CS dc))
    (middle : ∀ x, g.spec (f.spec x) = h.impl x) :
    (caller da dc (retain f) (retain g) (Erased.mk h)
      (by simpa using middle)).recover =
      Squares.vertical da dc (Squares.compose g f) h middle := by
  simp only [caller_recover, recover_retain, Erased.out_mk]

noncomputable def chosen (n : Nat) : Nat :=
  Classical.choose (show ∃ m, m = n from ⟨n, rfl⟩)

@[simp] theorem chosen_eq (n : Nat) : chosen n = n :=
  Classical.choose_spec (show ∃ m, m = n from ⟨n, rfl⟩)

noncomputable def present (alternate : Bool) (n : Nat) : Nat :=
  if alternate then chosen (chosen n) else chosen n

@[simp] theorem present_eq (alternate : Bool) (n : Nat) :
    present alternate n = n := by
  cases alternate <;> simp [present]

noncomputable def decode (x : Nat × Bool) : Nat := chosen x.1
noncomputable def tagged : Rep := ⟨Nat × Bool, Nat, decode⟩

@[simp] theorem decode_eq (x : Nat × Bool) : decode x = x.1 := by
  simp [decode]

def firstRun (x : Nat × Bool) : Nat × Bool := (x.1 + 3, !x.2)
def secondRun (x : Nat × Bool) : Nat × Bool := (2 * x.1, x.2)

noncomputable def firstModel (alternate : Bool) : Square tagged tagged where
  impl := firstRun
  spec := fun (n : Nat) => present alternate (n + 3)
  commutes := by intro x; simp [tagged, firstRun]

noncomputable def secondModel (alternate : Bool) : Square tagged tagged where
  impl := secondRun
  spec := fun (n : Nat) => present alternate (2 * n)
  commutes := by intro x; simp [tagged, secondRun]

def first (alternate : Bool) : Top tagged tagged where
  model := Erased.mk (firstModel alternate)
  value := firstRun
  correct := by simp [firstModel]

def second (alternate : Bool) : Top tagged tagged where
  model := Erased.mk (secondModel alternate)
  value := secondRun
  correct := by simp [secondModel]

abbrev semantic : Rep := ⟨Nat, Nat, id⟩

noncomputable def lowerModel (alternate : Bool) : Square semantic semantic where
  impl := fun n => present (!alternate) (2 * n + 6)
  spec := fun n => present alternate (2 * (n + 3))
  commutes := by intro n; simp [semantic, Nat.mul_add]

theorem middle_agrees (alternate : Bool) (n : Nat) :
    (second alternate).recover.spec ((first alternate).recover.spec n) =
      (Erased.mk (lowerModel alternate)).out.impl n := by
  simp [first, second, Realization.recover, firstModel, secondModel,
    lowerModel, Nat.mul_add]

def pasted (alternate : Bool) : Top (tagged.after id) (tagged.after id) :=
  caller id id (first alternate) (second alternate)
    (Erased.mk (lowerModel alternate)) (middle_agrees alternate)

def run (alternate : Bool) (x : Nat × Bool) : Nat × Bool :=
  (pasted alternate).value x

theorem run_pair (alternate : Bool) (x : Nat × Bool) :
    run alternate x = (2 * (x.1 + 3), !x.2) := rfl

theorem presentation_independent (x : Nat × Bool) :
    run false x = run true x := rfl

theorem pasted_recover (alternate : Bool) :
    (pasted alternate).recover =
      Squares.vertical id id
        (Squares.compose (secondModel alternate) (firstModel alternate))
        (lowerModel alternate)
        (by intro n; simp [Squares.compose, firstModel, secondModel,
          lowerModel, Nat.mul_add]) := by
  rw [pasted, caller_recover]
  simp only [first, second, Realization.recover, Erased.out_mk]

theorem pasted_commutes (alternate : Bool) (x : Nat × Bool) :
    decode (run alternate x) = (lowerModel alternate).spec (decode x) := by
  simpa only [Erased.out_mk, tagged, run, pasted, id] using
    caller_commutes id id (first alternate) (second alternate)
      (Erased.mk (lowerModel alternate)) (middle_agrees alternate) x

theorem pasted_all_semantics (alternate : Bool) (n : Nat) :
    (pasted alternate).recover.spec n = 2 * (n + 3) := by
  rw [pasted_recover]
  simp [Squares.vertical, lowerModel]

example : run false (0, false) = (6, true) := rfl
example : run false (4, true) = (14, false) := rfl
example : run true (0, false) = (6, true) := rfl
example : run true (4, true) = (14, false) := rfl

abbrev sparse : Rep := ⟨Unit, Nat, fun _ => 0⟩

theorem sparse_not_surjective : ¬ (∀ n : Nat, ∃ x : sparse.R, sparse.decode x = n) := by
  intro h
  obtain ⟨x, hx⟩ := h 1
  cases hx

def sparseCaller : Top (sparse.after id) (sparse.after id) :=
  caller id id (stagedIdentity sparse) (stagedIdentity sparse)
    (Erased.mk (verticalUnit (id : Nat → Nat))) (by intro n; simp [
      stagedIdentity, Realization.recover, Squares.identity, verticalUnit])

theorem sparse_recover :
    sparseCaller.recover =
      Squares.vertical id id
        (Squares.compose (Squares.identity sparse) (Squares.identity sparse))
        (verticalUnit (id : Nat → Nat)) (fun _ => rfl) := by
  rw [sparseCaller, caller_recover]
  simp only [stagedIdentity, Realization.recover, Erased.out_mk]

theorem sparse_all_semantics (n : Nat) : sparseCaller.recover.spec n = n := by
  rw [sparse_recover]
  rfl

abbrev emptyRep : Rep := ⟨Empty, Nat, Empty.elim⟩

def emptyCaller : Top (emptyRep.after id) (emptyRep.after id) :=
  caller id id (stagedIdentity emptyRep) (stagedIdentity emptyRep)
    (Erased.mk (verticalUnit (id : Nat → Nat))) (by intro n; simp [
      stagedIdentity, Realization.recover, Squares.identity, verticalUnit])

theorem empty_recover :
    emptyCaller.recover =
      Squares.vertical id id
        (Squares.compose (Squares.identity emptyRep) (Squares.identity emptyRep))
        (verticalUnit (id : Nat → Nat)) (fun _ => rfl) := by
  rw [emptyCaller, caller_recover]
  simp only [stagedIdentity, Realization.recover, Erased.out_mk]

theorem empty_all_semantics (n : Nat) : emptyCaller.recover.spec n = n := by
  rw [empty_recover]
  rfl

theorem observation_model_separation :
    SquareKit.ExecutableRealization.Examples.falseModel.value =
      SquareKit.ExecutableRealization.Examples.trueModel.value ∧
    SquareKit.ExecutableRealization.Examples.falseModel.model ≠
      SquareKit.ExecutableRealization.Examples.trueModel.model :=
  SquareKit.ExecutableRealization.Examples.observation_does_not_recover_model

def extended (alternate : Bool) : Top (tagged.after id) tagged :=
  stagedHorizontal (first alternate) (pasted alternate)

def runExtended (alternate : Bool) (x : Nat × Bool) : Nat × Bool :=
  (extended alternate).value x

theorem extended_value (alternate : Bool) :
    (extended alternate).value = fun x => firstRun ((pasted alternate).value x) := rfl

theorem extended_recover_pasted (alternate : Bool) :
    (extended alternate).recover =
      Squares.compose (firstModel alternate) (pasted alternate).recover := by
  change (horizontal (first alternate) (pasted alternate)).recover = _
  rw [recover_horizontal]
  simp only [first, Realization.recover, Erased.out_mk]

theorem pasted_eq_horizontal (alternate : Bool) :
    pasted alternate = horizontal (second alternate) (first alternate) := by
  apply Realization.ext
  · simp only [pasted, caller, stagedVertical, stagedHorizontal, horizontal,
      first, second, Erased.out_mk]
    apply Square.ext
    · intro x
      rfl
    · intro n
      simp [Squares.vertical, Squares.compose, lowerModel, firstModel, secondModel]
  · rfl

theorem extended_assoc (alternate : Bool) :
    extended alternate =
      horizontal (horizontal (first alternate) (second alternate)) (first alternate) := by
  change horizontal (first alternate) (pasted alternate) = _
  rw [pasted_eq_horizontal]
  exact horizontal_assoc _ _ _

theorem extended_full_composition (alternate : Bool) :
    (extended alternate).recover =
      Squares.compose (firstModel alternate)
        (Squares.compose (secondModel alternate) (firstModel alternate)) := by
  rw [extended_recover_pasted, pasted_eq_horizontal, recover_horizontal]
  simp only [first, second, Realization.recover, Erased.out_mk]

theorem extended_full_assoc (alternate : Bool) :
    (extended alternate).recover =
      Squares.compose (Squares.compose (firstModel alternate) (secondModel alternate))
        (firstModel alternate) := by
  rw [extended_full_composition]
  exact Squares.compose_assoc _ _ _

theorem extended_selected_assoc (alternate : Bool) :
    (extended alternate).value =
      (horizontal (horizontal (first alternate) (second alternate)) (first alternate)).value :=
  congrArg (fun r => r.value) (extended_assoc alternate)

theorem runExtended_pair (alternate : Bool) (x : Nat × Bool) :
    runExtended alternate x = (2 * (x.1 + 3) + 3, x.2) := by
  rcases x with ⟨n, b⟩
  cases b <;> rfl

theorem extended_presentation_independent (x : Nat × Bool) :
    runExtended false x = runExtended true x := rfl

theorem extended_all_semantics (alternate : Bool) (n : Nat) :
    (extended alternate).recover.spec n = 2 * (n + 3) + 3 := by
  rw [extended_full_composition]
  simp [Squares.compose, firstModel, secondModel]

theorem extended_commutes (alternate : Bool) (x : Nat × Bool) :
    decode (runExtended alternate x) =
      (extended alternate).recover.spec (decode x) :=
  selected_commutes (extended alternate) x

example : runExtended false (0, false) = (9, false) := rfl
example : runExtended false (4, true) = (17, true) := rfl
example : runExtended true (0, false) = (9, false) := rfl
example : runExtended true (4, true) = (17, true) := rfl

end RealizationAuthorTrial.DC
