import Rows
import Applications.Stack.WordCode

namespace DocumentEdit
open FirstOrderCompiler Field

open StackMachine.WordCode (Mark emit meaning emit_eq)

def pageTy := Ty.prod .base .base
abbrev BitTerm := Term (Mark Bool) [pageTy] .base
abbrev PageTerm := Term (Mark Bool) [pageTy] pageTy

def select : Field → BitTerm
  | heading => .fst (.var .here)
  | body => .snd (.var .here)

def project (r : Row) := emit r.2 (select r.1)
def lower (p : Plan) : PageTerm := .pair (project p.1) (project p.2)

theorem project_eq (r : Row) (d : Document) :
    eval meaning (project r) ((),d) = lookup d r := by
  obtain ⟨i,w⟩ := r
  cases i <;> rw [project,emit_eq] <;> rfl

theorem lower_eq (p : Plan) (d : Document) :
    eval meaning (lower p) ((),d) = decode p d :=
  Prod.ext (project_eq p.1 d) (project_eq p.2 d)

def execute (p : Plan) (d : Document) {s} (z : StackMachine.Stack Word s) :=
  StackMachine.WordCode.execute (lower p) ((),d) z

theorem execute_eq (p : Plan) (d : Document) {s} (z : StackMachine.Stack Word s) :
    execute p d z = (decode p d,z) := by
  rw [execute,StackMachine.WordCode.execute_eq,lower_eq]
  rfl

theorem end_to_end (e : Edit) (d : Document) {s} (z : StackMachine.Stack Word s) :
    execute (plan e) d z = (run e d,z) := by
  rw [execute_eq,correct]

def newRun : Document × (Word × Unit) :=
  execute (plan newTrial) ([true,false],[true,false]) (s := [.base]) ([false,true,true],())

theorem newChecked :
    newRun = (([true,false,true],[true,false,false]),([false,true,true],())) := by
  rw [newRun,end_to_end,newResult]
  rfl

end DocumentEdit
