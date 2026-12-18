import Applications.Memoization.TupleCases
import Applications.Memoization.Stencil
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-! # Tuple selection in a trellis input and a stencil -/
set_option autoImplicit false
set_option warningAsError true
namespace Examples.TupleCases
open Applications.Memoization Applications.Memoization.TupleCases

theorem cons_eq {α : Type} {n : Nat} (a : α) (tail : Fin n → α) :
    Matrix.vecCons a tail = select .induction a tail := rfl

def columns : Fin 17 → Nat := ![1,1,1,1,1,2,2,2,2,2,4,4,7,7,3,3,5]

def indexed (i : Fin 17) : Nat :=
  (#[1,1,1,1,1,2,2,2,2,2,4,4,7,7,3,3,5] : Array Nat)[i.val]'i.isLt

theorem columns_eq : columns = indexed := by
  funext i
  fin_cases i <;> rfl

theorem stencil_eq {α : Type} (xs : List α) (op : α → α → α)
    (next : Fin xs.length → Fin xs.length) (m : Mode) (n : Nat) :
    (Stencil.stored op next (chain m xs) n).get = Stencil.composed op next xs.get n := by
  rw [Stencil.stored_eq, show chain m xs = xs.get from funext (chain_get m xs)]

end Examples.TupleCases
