import Pinned

namespace Installation.Ordered.Example
open Applications.Selection.CoordinateQueries

def bank : Nat → Cell 4
  | 1 => some ⟨[],["plain"]⟩
  | 2 => some ⟨[0],["soft"]⟩
  | 3 => some ⟨[0],["loud"]⟩
  | 4 => some ⟨[1,2],[]⟩
  | 5 => some ⟨[2,1],[]⟩
  | 6 => some ⟨[0],["echo"]⟩
  | 7 => some ⟨[3],[]⟩
  | _ => none

def pins : Pins 4 := fun i => some (i.val - 3)

def edit (old : Pins 4) (i : Fin 8) (key : Option Nat) : Pins 4 :=
  fun j => if i = j then key else old j

def inspect (p : Pins 4) := load 3 (view bank p) 9

def initial : Entry bank 3 where
  source := pins
  keys := [3,7,1,5,0,4,2,6]
  result := [(0,["plain"]),(1,["soft"]),(2,["loud"]),(3,[])]
  valid := ⟨9,_,rfl,rfl⟩

def result (p : Pins 4) :=
  (inspect p).bind fun (_,out) => out

private theorem same : initial.check pins = true := by decide
private theorem known : result pins = some initial.result := by decide

private theorem unknown : initial.check (edit pins 1 none) = false ∧
    inspect (edit pins 1 none) = none := by decide

private theorem shadow : initial.check (edit pins 1 (some 6)) = false ∧
    result (edit pins 1 (some 6)) =
      some [(0,["plain"]),(1,["echo"]),(2,["loud"]),(3,[])] := by decide

private theorem reverse : initial.check (edit pins 7 (some 5)) = false ∧
    result (edit pins 7 (some 5)) =
      some [(0,["plain"]),(2,["loud"]),(1,["soft"]),(3,[])] := by decide

private theorem reject_cycle : inspect (edit pins 7 (some 7)) = some
    ([(3,none),(7,bank 7)],none) := by decide

def recycled (i : Nat) := if i = 4 then bank 5 else bank i

private theorem stale : initial.check pins = true ∧
    ((load 3 (view recycled pins) 9).bind fun (_,out) => out) ≠ some initial.result := by decide


/-- Neither published generation is acceptable, but checking the early
slots against the first and the lower slots against the second can pass. -/
private theorem torn :
    let a := edit pins 7 (some 5)
    let b := edit pins 1 (some 6)
    initial.check a = false ∧ initial.check b = false ∧
      initial.check (fun i => if i.val < 4 then a i else b i) = true ∧
      result a ≠ some initial.result ∧ result b ≠ some initial.result := by decide

theorem replay : ∃ trace, inspect pins = some (trace,some initial.result) ∧
    trace.map Prod.fst = initial.keys :=
  initial.pinned pins same

end Installation.Ordered.Example
