import Examples.PacketOrder

open PacketTransfer PacketOrder Applications.Matroid SyndromeDecoder TrellisOrder
open Examples.MatroidBlockOrder

@[noinline] def timed {A B : Type} (f : A → B) (a : A) : IO (B × Nat) := do
  let start ← IO.monoNanosNow
  let x := f a
  let stop ← IO.monoNanosNow
  return (x,stop-start)

def discover (w : Nat) :=
  chooseAt p (optimizeBlocks p q parts columns) w

def search : IO Unit := do
  for w in [1,2,3] do
    let (entry,elapsed) ← timed discover w
    IO.println s!"search {w} {elapsed} {repr (entry.map fun a => (a.value,a.order))}"

    let winner := if w == 1 then none else if w == 2 then some (102,smallOrder)
      else some (98,fastOrder)
    unless entry.map (fun a => (a.value,a.order)) == winner do
      throw <| IO.userError "different discovery order"
    let o := widthCap 17 w
    let table := SubsetOrder.build q (boundary parts o dim) 64 (internal parts o dim)
    let expected := if w == 1 then lower1 else if w == 2 then lower2 else lower3
    unless table.map SubsetOrder.Entry.value == expected do
      throw <| IO.userError "different discovery table"
    IO.println s!"bounds {w} {repr expected}"

def replay (w : Nat) (a : Array Nat) (e : Perm) (r : Request) : IO Unit := do
  let (ok,elapsed) ← timed (verify noise r w a) e
  unless ok do throw <| IO.userError "invalid certificate"
  IO.println s!"certificate {w} {a[63]?.getD 0} {elapsed}"

def execute (e : Perm) : IO Unit := do
  let order := List.ofFn e
  let (layers,setup) ← timed install order
  let claim := record layers noise
  let ys := List.replicate 16 noise
  let (one,cold) ← timed (fun xs => dispatch order xs .rebuild) [noise]
  let (many,hot) ← timed (batch layers) ys
  unless many == List.replicate 16 (one.head!) && support one.head! == claim.assignment do
    throw <| IO.userError "different assignments"
  IO.println s!"plan {order.map Fin.val} {claim.calls} {claim.widths} {claim.assignment.map Fin.val} {claim.mismatches} {setup} {cold} {hot}"

def main (args : List String) : IO Unit := do
  if args == ["search"] then return ← search
  if args == ["four"] then
    replay 2 lower2 small (.exact reference)
    return ← execute small
  unless args.isEmpty do throw <| IO.userError "expected no arguments, four or search"
  let (lower,elapsed) ← timed (fun a => decide (CheckLower 1 a)) lower1
  unless lower && lower1[63]! > 68 do throw <| IO.userError "bad impossibility proof"
  IO.println s!"obstruction {elapsed}"
  replay 2 lower2 small (.exact reference)
  replay 3 lower3 fast .any
  replay 3 lower3 stable (.exact reference)
  unless !verify noise (.exact reference) 3 lower3 fast &&
      !verify noise .any 3 (lower3.set! 63 99) fast do throw <| IO.userError "bad acceptance"
  for e in [p,swapFirst,small,fast,stable] do execute e
