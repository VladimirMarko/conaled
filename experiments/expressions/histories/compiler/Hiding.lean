import Specialize

namespace HistoryCompiler
open Branches FirstOrderCompiler FirstOrderRelations

abbrev graph : Relational.RelRep := ⟨Runs,Runs,fun p q => hide p = q⟩

theorem switch_hide (p l r : Runs) :
    hide (switchRuns p l r) = switchRuns (hide p) (hide l) (hide r) := by
  unfold switchRuns
  rw [distribute]
  congr 1
  funext b
  cases b <;> rfl

theorem compatible : Compatible graph (operations full) (operations visible) := by
  intro a b op x y h
  cases op with
  | bit | fail => rfl
  | emit b => cases b <;> rfl
  | alt =>
    change hide x.1 = y.1 ∧ hide x.2 = y.2 at h
    change hide (x.1 ++ x.2) = y.1 ++ y.2
    rw [← h.1, ← h.2]
    exact List.map_append
  | pick =>
    change hide x.1 = y.1 ∧ hide x.2.1 = y.2.1 ∧ hide x.2.2 = y.2.2 at h
    change hide (switchRuns x.1 x.2.1 x.2.2) = switchRuns y.1 y.2.1 y.2.2
    rw [switch_hide, h.1, h.2.1, h.2.2]

theorem eval_hide (code : Code Γ) (x y : Val Runs (context Γ))
    (h : Related graph (context Γ) x y) :
    hide (eval (operations full) code x) = eval (operations visible) code y :=
  eval_related graph _ _ compatible code h

theorem visible_run (p : P n) (u : Slots n Γ) (x y : Val Runs (context Γ))
    (h : Related graph (context Γ) x y) (v : Fin n → Bool) (hx : Pure full x u v) :
    eval (operations visible) (lower p u) y = run visible p v := by
  rw [← eval_hide _ x y h, agrees _ p u x v hx, preserves]

/-- Stack execution respects the graph even away from encoded source programs. -/
theorem stack_hide (code : Code Γ) (x y : Val Runs (context Γ))
    (h : Related graph (context Γ) x y) (s : List Ty) (z : StackMachine.Stack Runs s) :
    let machine := fun event input =>
      StackMachine.run (operations event)
        ((compile (StackMachine.target Op (operations event)) code).code s) (input,z)
    (hide (machine full x).1,z) = machine visible y := by
  dsimp only
  rw [StackMachine.compile_correct, StackMachine.compile_correct, eval_hide code x y h]

end HistoryCompiler
