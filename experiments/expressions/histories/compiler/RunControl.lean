import Hiding
import Expansion
import OpenRuns

/-! Run actual compiled artifacts at a closed and an open input. -/
namespace HistoryTest
open Branches

def dropped : P 0 := .seq (.pure false) (.branch 0 .fail (.emit true))
def offered : P 0 := .alt (.pure false) (.pure true)

def stack (p : P 0) : Runs := HistoryCompiler.invoke full p Fin.elim0
def closure (p : P 0) : Runs := HistoryClosures.invoke full p Fin.elim0

theorem stack_pruning :
    (stack offered).take 1 = (stack (.pure false)).take 1 ∧
    stack blocked = onePublic ∧ stack dropped = [] := by decide +kernel

theorem closure_pruning :
    (closure offered).take 1 = (closure (.pure false)).take 1 ∧
    closure blocked = onePublic ∧ closure dropped = [] := by decide +kernel

def openPair : P 1 := .seq (.alt (.read 0) (.read 0))
  (.seq (.branch 0 (.emit false) (.emit true)) (.read 1))

def results (b : Bool) : Runs := [([b],b),([b],b)]

example (b : Bool) : HistoryCompiler.invoke full openPair (fun _ => b) = results b := by
  cases b <;> decide +kernel

example (b : Bool) : HistoryClosures.invoke full openPair (fun _ => b) = results b := by
  cases b <;> decide +kernel

example : HistoryCompiler.invoke visible openPair (fun _ => false) =
    [([],false),([],false)] := by decide +kernel

example : stack (HistoryCost.chain 2) = closure (HistoryCost.chain 2) := by decide +kernel

end HistoryTest

open Branches HistoryCost in
#eval [0, 1, 2, 5, 10].map fun d =>
  let p : P 0 := chain d
  let a := HistoryCompiler.bytecode full p
  let b := HistoryClosures.code p
  (d, StackMachine.Traversal.calls a, sites b, SquareKit.ClosurePersistence.codeCells b)
