import Examples.SlotVisits

/-! # A miss followed by a hit on the returned slot cache -/
set_option autoImplicit false
set_option warningAsError true
open Applications.Memoization Examples.SlotVisits

def probe (S : Storage (Fin 17)) (i : Fin 17) (seed : Nat) (empty : S.State Nat) : IO Unit := do
  let a := S.call i (fun s => ((seed,s),0)) empty
  let b := S.call i (fun s => ((seed + 1,s),0)) a.1.2
  (← IO.getStdout).putStrLn s!"{a.1.1} {a.2} {b.1.1} {b.2}"

def main : IO Unit := do
  for i in [0,1,2,6,10,16] do
    if h : i < 17 then
      let empty := (Slots.setup (V := Nat) 17).1
      probe (inductionStorage 17) ⟨i,h⟩ (2^70+i) empty
      probe (Slots.storage 17) ⟨i,h⟩ (2^70+i) empty
