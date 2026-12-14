import Examples.SlotLibrary.Demand
import SharedCases

open SquareKit.Author Schedule SharedCases AuthorText

def tree : Nat → Term
  | 0 => .var false
  | n+1 => let t := tree n; user_diff Bool t t

def copies (base : Term) : Nat → Term
  | 0 => base
  | n+1 => let t := copies base n; user_diff Bool t t

def elapsed (n : Nat) (f : Nat → Nat) : IO Unit := do
  let start ← IO.monoNanosNow
  let mut total := 0
  for i in [:n] do
    total := total + f i
  let stop ← IO.monoNanosNow
  IO.print s!" {(stop-start)/n}ns ({total})"

def timeCase (power n : Nat) : IO Unit := do
  let p := copies both power
  let q := copies (user_diff Bool repeated user_source) power
  let a := traceOf p
  let l := schedule a
  let t := tree 4
  let u := tree 5
  let σ := fun (i : Nat) (x : Bool) =>
    if x then (show Term from .var true) else if i % 2 == 0 then t else u
  IO.print s!"{a.length} requests, {l.length} retained, {n} samples:"
  IO.print " trace"
  elapsed n fun i => (traceOf (if i % 2 == 0 then p else q)).length
  IO.print " schedule"
  elapsed n fun i => (compact (number a i)).length
  let compareChecks := fun (label : String) (f : Nat → Bool → Term) => do
    IO.print s!" {label} direct"
    elapsed n fun i =>
      if (conflict user_lang user_status user_wants Bool Bool (f i) a).isSome then 1 else 0
    IO.print " shared"
    elapsed n fun i => if (check l (assign (f i))).isSome then 1 else 0
    IO.print " demand"
    elapsed n fun i => if (demand l (assign (f i))).isSome then 1 else 0
  compareChecks "value" σ
  compareChecks "slot" (fun i x => .var (x != (i % 2 == 0)))
  compareChecks "bad" (fun i x => if x then σ i false else user_forbidden)
  IO.println ""

def main : IO Unit := do
  timeCase 0 240
  timeCase 5 20
  timeCase 9 8
