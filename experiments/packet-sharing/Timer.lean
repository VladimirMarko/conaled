import Examples.DecoderMeter

open PacketTransfer Applications.Matroid SyndromeDecoder Examples.MatroidBlockOrder

@[noinline] def timed {A B : Type} (f : A → B) (a : A) : IO (B × Nat) := do
  let start ← IO.monoNanosNow
  let x := f a
  let stop ← IO.monoNanosNow
  return (x,stop-start)

def main (args : List String) : IO Unit := do
  let order := if args.contains "swap" then List.ofFn swapFirst else fixed
  let n := if args.contains "repeat" then 16 else 1
  let (layers,setup) ← timed install order
  let claim := record layers noise
  let (ok,check) ← timed (accepts order noise) claim
  let (stale,edit) ← timed (accepts order 0) claim
  unless ok && !stale do throw <| IO.userError "replay mismatch"
  IO.println s!"{repr claim} setup={setup} check={check} changed={edit}"
  let ys := List.range n |>.map fun i => if i%2 == 0 then noise else (0 : Input)
  for _ in [:5] do
    let (cold,a) ← timed (fun xs => dispatch order xs .rebuild) ys
    let (hot,b) ← timed (batch layers) ys
    let (answers,c) ← timed (List.map support) hot
    unless cold == hot && answers == (List.range n).map (fun i =>
        if i%2 == 0 then claim.assignment else []) do throw <| IO.userError "answer mismatch"
    IO.println s!"{n} rebuild={a} retained={b} report={c}"
