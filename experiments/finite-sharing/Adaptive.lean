import Applications.Matroid.PivotTariff

/-! Compare traces, then replay the tariff separately on the observed steps. -/
set_option autoImplicit false
set_option warningAsError true
open Applications.Matroid.PivotScan Tariff

def check (r : Nat) (input : Array Nat) (expected : List (Nat × Nat)) : IO Unit := do
  let v := fun (x : Nat) (i : Fin r) => if input[x]!.testBit i.val then (1 : Fin 2) else 0
  let xs := List.range input.size
  let rows := fun (ys : List (Nat × Fin r)) => ys.map fun (x,i) => (x,i.val)
  let div := fun (x y : Fin 2) => x * y
  unless rows (trace div v .composed xs) == expected &&
      rows (vectorTrace div v xs) == expected do
    throw <| IO.userError "Unexpected reference"
  IO.println s!"r={r} columns={input} pivots={repr expected}"
  for (name,policy) in [("eager",fun _ => Storage.eager),
      ("frozen",fun _ => Storage.frozen),("selected",select 4 r)] do
    unless rows (adaptiveTrace div v policy xs) == expected do
      throw <| IO.userError "Unexpected pivot sequence"
    let mut s : History (Fin 2) Nat r := ⟨[],[]⟩
    let mut cost := 0
    let mut plan := 0
    let mut tests := 0
    for x in xs do
      let d := s.bank.length
      let m := policy d
      let next := advance div v policy s x
      let hit := if next.pivots.length == d then none else next.pivots.head?.map Prod.snd
      unless (hit.map Fin.val) == (expected.lookup x) && price 4 d hit m ≤ quote 4 r d m do
        throw <| IO.userError "Invalid observation or price"
      cost := cost + price 4 d hit m
      tests := tests + probes hit
      if name == "selected" then plan := plan + d + 3
      s := next
    IO.println s!"{name} price={cost} plan={plan} tests={tests} retained={s.bank.length*r}"

def main : IO Unit := do
  check 8 #[1,128,2,3,3,0,4] [(0,0),(1,7),(2,1),(6,2)]
  check 8 #[1,128,2,10,3,0,4] [(0,0),(1,7),(2,1),(3,3),(6,2)]
  check 12 #[1,2,3,3,3,3,3,3,3,3,4,8,16,32,3,3,3,3,3,3,3,3]
    [(0,0),(1,1),(10,2),(11,3),(12,4),(13,5)]
  check 64 #[1,1,1,1,1,1,1,1,1,1,2] [(0,0),(10,1)]
  check 4 #[0,0,0] []
  check 0 #[0,0] []
