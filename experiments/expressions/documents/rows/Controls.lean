import Express
import Stack

namespace DocumentEdit
open Field

def blank : Document := ([],[])
def answer : Document := ([false],[false,true,false])

example : plan trial = ((heading,[]),(heading,[true,false])) := rfl

example (d : Document) : run (.scoped (.scoped trial)) d = run trial d :=
  congrFun (nested trial) d

def wrongCopy : Edit := .seq (.scoped (.seq (.add heading true) (.copy body))) (.add body false)
def early : Edit := .seq (.seq (.scoped (.add heading true)) (.copy heading)) (.add body false)

example : run wrongCopy ([],[true]) = run trial ([],[true]) := rfl
example : run wrongCopy blank ≠ run trial blank := by decide
example : run early marker ≠ run trial marker := by decide

/-- Temporary writes must remain visible inside the scope. -/
example : run (.scoped (.add heading true)) = run .skip ∧
    run (.scoped (.seq (.add heading true) (.copy heading))) blank ≠
      run (.scoped (.seq .skip (.copy heading))) blank :=
  ⟨append_scoped _,by decide⟩

example : run (.seq (.scoped (.add heading true)) (.copy heading)) blank ≠
    run (.seq (.add heading true) (.copy heading)) blank := by decide

def forged (_ : Document) := answer

example : forged marker = run trial marker := rfl

theorem outside : ¬Member forged := by
  intro h
  have good : Member (run trial) := ⟨plan trial,(funext (correct trial)).symm⟩
  have bad : forged = run trial := (identifies h good).mp rfl
  exact (by decide : answer ≠ ([],[true,false])) (congrFun bad blank)

example (e : Edit) : run (realize (plan e) (ordered e)) = run e := by
  funext d
  rw [← correct,plan_realize,correct]

def exchange : Plan := ((body,[]),(heading,[]))

theorem swap (d : Document) : decode exchange d = (d.2,d.1) := by
  simp [decode,exchange,both,lookup,read]

theorem impossible : ¬∃ e, run e = decode exchange := by
  rw [all_inputs]
  simp [Ordered,exchange]

def writes : Edit → Nat
  | .skip => 0
  | .copy _ | .add _ _ => 1
  | .seq p q => writes p + writes q
  | .scoped p => writes p

theorem lost : ¬∃ count : Plan → Nat, ∀ e, count (plan e) = writes e := by
  rintro ⟨f,h⟩
  exact Nat.zero_ne_one ((h .skip).symm.trans (h (.scoped (.add heading true))))

theorem whole (d : Document) {s} (z : StackMachine.Stack Word s) :
    execute (plan trial) d z = ((d.1,d.1 ++ [true,false]),z) := by
  rw [end_to_end,trial_result]

def withTail (p : Plan) (d : Document) (w : Word) : Document × Word × Unit :=
  execute p d (s := [.base]) (w,())

example : withTail (plan trial) marker [true] = (answer,[true],()) := by decide +kernel
example : withTail exchange marker [] = (([true],[false]),[],()) := by decide +kernel

end DocumentEdit
