import OpenRuns
import Applications.Stack.Retain

namespace HistoryCompiler
open FirstOrderCompiler

def previous : (n : Nat) → Fin n → Var (ctx n) .base
  | 0 => Fin.elim0
  | n+1 => Fin.cases .here (fun i => .there (previous n i))

theorem slot_previous (n : Nat) (i : Fin n) : slot n i = previous n i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact congrArg Var.there (ih i)

theorem retain_previous (n : Nat) (i : Fin n) (s : List Ty) :
    StackMachine.retain (args n i) s =
      StackMachine.retain (.var (previous n i)) s := by
  unfold args
  rw [slot_previous]

end HistoryCompiler
