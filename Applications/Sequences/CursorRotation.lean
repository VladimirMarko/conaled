import Applications.Sequences.CursorExtension
import Applications.Sequences.FIFOExtension

/-! Interpret the existing FIFO signature on a selected ordinal.
A rotation changes the queue in one step, so the end stays the end. -/
namespace Sequences.AbstractFIFO.CursorExtension
open CategoricalCompiler
variable {α Q : Type}

def turn (a : Ops α Q) (size : Q → Nat) : Cursor Q size → Cursor Q size :=
  resize (Extension.rotate a)

theorem turn_position (d : Cursor (List α) List.length) :
    (turn (lists α) List.length d).position.val = d.position.val := by
  have len : (Extension.rotate (lists α) d.value).length = d.value.length := by
    cases d.value with
    | nil => rfl
    | cons x xs => exact (List.length_append (as := xs) (bs := [x]))
  change min _ (Extension.rotate (lists α) d.value).length = _
  rw [len]
  exact Nat.min_eq_left (Nat.le_of_lt_succ d.position.isLt)

variable (a : Ops α Q) {rel : Q → List α → Prop} {size : Q → Nat}
  (old : Simulation a (lists α) rel) (admitType : Admissible rel size)

include old admitType in
theorem turn_related {c : Cursor Q size} {d : Cursor (List α) List.length}
    (h : Related rel c d) :
    Related rel (turn a size c) (turn (lists α) List.length d) :=
  resize_related admitType _ _ (fun _ _ => Extension.rotate_related old) h

def meaning (a : Ops α Q) (size : Q → Nat) :
    {s t : Ty} → Extension.Prim α s t → Val (Cursor Q size) s → Val (Cursor Q size) t
  | _, _, .inl p => Syntax.meaning (ops a size) p
  | _, _, .inr .rotate => turn a size

def primitives :
    STLCRelations.Primitives ⟨Cursor Q size, Cursor (List α) List.length, Related rel⟩
      (Extension.Prim α) (meaning (lists α) List.length) where
  impl p := match p with
    | .inl (.command c) => step (ops a size) c
    | .inr .rotate => turn a size
  correct p := by
    cases p with
    | inl p =>
      cases p with
      | command c => exact ((simulation a old admitType).stepSquare c).preserves
    | inr p => cases p; exact turn_related a old admitType

abbrev Program (α : Type) := Term (Extension.Prim α) [.base] .base

def execute (t : Program α) (c : Cursor Q size) : Cursor Q size :=
  (compile (STLCRelations.target _ (primitives a old admitType)) t).impl ((), c)

def reference (t : Program α) (d : Cursor (List α) List.length) :=
  eval (meaning (lists α) List.length) t ((), d)

theorem execute_related (t : Program α) {c : Cursor Q size} {d : Cursor (List α) List.length}
    (h : Related rel c d) :
    Related rel (execute a old admitType t c) (reference t d) :=
  STLCRelations.compile_preserves _ (primitives a old admitType) t
    (r := ((), c)) (s := ((), d)) (show True ∧ Related rel c d from ⟨trivial, h⟩)

theorem execute_selected (t : Program α) {c : Cursor Q size} {d : Cursor (List α) List.length}
    (h : Related rel c d) :
    Fin.cast (congrArg (fun n => n+1) (admitType _ _ (execute_related a old admitType t h).1))
      (execute a old admitType t c).position = (reference t d).position :=
  selected_transport admitType (execute_related a old admitType t h)

theorem rotate_preserves {c : Cursor Q size} {d : Cursor (List α) List.length}
    (h : Related rel c d) :
    (execute a old admitType (Extension.program []) c).position.val = c.position.val :=
  (execute_related a old admitType (Extension.program []) h).2.trans
    ((turn_position d).trans h.2.symm)

end Sequences.AbstractFIFO.CursorExtension
