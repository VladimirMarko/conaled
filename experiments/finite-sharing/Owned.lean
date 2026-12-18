import Applications.Matroid.PivotSweep
import Applications.Memoization.StencilSweep

/-! Run one named control per process to isolate the native write records. -/
set_option autoImplicit false
set_option warningAsError true
open Applications.Matroid.PivotScan Tariff Applications.Memoization

@[noinline] def pivot (name : String) (input : Array Nat) : IO Unit := do
  let v := fun (x : Nat) (i : Fin 12) => if input[x]!.testBit i.val then (1 : Fin 2) else 0
  let xs := List.range input.size
  let div := fun (x y : Fin 2) => x * y
  let expected : List (Nat × Fin 12) := [(0,0),(1,1),(10,2),(11,3),(12,4),(13,5)]
  let rows := match name with
    | "reference" => vectorTrace div v xs
    | "adaptive" => adaptiveTrace div v (select 4 12) xs
    | _ => fusedTrace div v xs
  unless rows == expected do throw <| IO.userError "Pivot mismatch"
  if name != "pivot" then
    IO.println s!"{name} {repr rows}"
    return
  for w in [0,2] do
    let mut d := 0
    let mut costs := (0,0,0,0)
    for x in xs do
      let hit := rows.lookup x
      let (a,b,c,e) := costs
      costs := (a + fusedPrice 4 w d hit,b + withWrites 4 w d hit .eager,
        c + withWrites 4 w d hit .frozen,e + withWrites 4 w d hit (select 4 12 d) + d + 3)
      if hit.isSome then d := d+1
    unless costs == (if w == 0 then (8377,9325,9527,9250) else (10801,11749,9987,11042)) do
      throw <| IO.userError "Tariff mismatch"
    IO.println s!"writes={w} {repr costs}"

/-- Deliberately retain the original across an otherwise legal sweep. -/
@[noinline] def alias (x : Vector Nat 4) : Vector Nat 4 × Option (Vector Nat 4) :=
  (Stencil.overwrite (· + ·) (· + 1) (some 0) x,some x)

@[noinline] def stencil (name : String) (seed : Nat) : Vector Nat 4 × Option (Vector Nat 4) :=
  let f := fun i : Fin 4 => seed + i.val
  if name == "repeat" then (Stencil.iterate (· + ·) (· + 1) f 3,none)
  else
    let x := Vector.ofFn f
    match name with
    | "alias" => alias x
    | "keep" => Stencil.run (· + ·) (· + 1) true x
    | "unsafe" => Stencil.run (· + ·) (· - 1) false x
    | "direct" => Stencil.run (· + ·) id false x
    | _ => Stencil.run (· + ·) (· + 1) false x

def main (args : List String) : IO Unit := do
  let [name,seed] := args | throw <| IO.userError "Expected control and seed"
  if name == "pivot" || name == "reference" || name == "adaptive" then
    return ← pivot name #[seed.toNat?.getD 1,2,3,3,3,3,3,3,3,3,4,8,16,32,3,3,3,3,3,3,3,3]
  let some a := seed.toNat? | throw <| IO.userError "Expected a number"
  let (out,old) := stencil name a
  let f := fun i : Fin 4 => a + i.val
  let next : Fin 4 → Fin 4 := match name with
    | "unsafe" => (· - 1)
    | "direct" => id
    | _ => (· + 1)
  let keep := name == "alias" || name == "keep"
  let expected := Stencil.stored (· + ·) next f (if name == "repeat" then 3 else 1)
  unless out == expected && old == (if keep then some (Vector.ofFn f) else none) do
    throw <| IO.userError "Output mismatch"
  IO.println s!"{name} {repr out.toList} {repr (old.map Vector.toList)}"
