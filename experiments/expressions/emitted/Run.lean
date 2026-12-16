import Compare

namespace StreamBlocks
open FirstOrderCompiler StackMachine CounterZip Ordinary

set_option autoImplicit false
set_option warningAsError true

def literal : {a b : Ty} → Op a b → String
  | _, _, .lit n => s!"LIT({n})"
  | _, _, op => name op

def display {a b : Ty} {s t : List Ty} : Flow Op a s b t → List String
  | .block p => listing literal p
  | .note m => [s!"NOTE({m})"]
  | .seq p q => display p ++ display q
  | .branch p q => ["IF"] ++ display p ++ ["ELSE"] ++ display q ++ ["END"]

structure Scores where
  labels : Array State := #[]
  pulls : Nat := 0
  spent : Nat := 0
  increments : Nat := 0
  sums : Nat := 0
  tests : Nat := 0
  bounds : Nat := 0
  deriving Repr, DecidableEq

def collect (r : Scores) (xs : List String) : Scores :=
  { r with
    pulls := r.pulls+1, spent := r.spent+xs.length,
    increments := r.increments+xs.count "INC", sums := r.sums+xs.count "ADD",
    tests := r.tests+xs.count "REM", bounds := r.bounds+xs.count "LT" }

abbrev Tick (a : Ty) := Flow Op (FirstOrderCompiler.context [a]) [] (.prod (.prod .base two) a) []

def drive {a : Ty} (tick : Tick a) : Nat → Scores × Option (Val Nat a) → Scores × Option (Val Nat a)
  | 0, x => x
  | _+1, (r,none) => (r,none)
  | n+1, (r,some v) =>
    let z := trace tick (((),v),())
    let w := collect r z.2
    match unpackAt a z.1.1 with
    | .inl none => (w,none)
    | .inl (some (pair,t)) => drive tick n ({w with labels := w.labels.push pair},some t)
    | .inr t => drive tick n (w,some t)

def summary (kind : String) (r : Scores) (s : Option (Val Nat pos)) : String :=
  let message := r.labels.toList.map fun (x,y) => s!"{x}:{y}"
  let last := match s with
    | none => "done"
    | some ((a,b),(f,x)) => s!"{a}:{b}:{f}:{x}"
  s!"{kind} {r.pulls} {r.spent} {r.increments} {r.sums} {r.tests} {r.bounds} {last} [{String.intercalate "," message}]"

def report {a : Ty} (kind : String) (projectState : Val Nat a → Val Nat pos)
    (initial : Program Op .unit [] a []) (tick : Tick a) (ks : List Nat) : IO Unit := do
  IO.println s!"setup {kind} {initial.instructions} {tick.size}"
  IO.println (String.intercalate " " (listing literal initial))
  IO.println (String.intercalate " " (display tick))
  let mut r := (defaultScore, some (run denote initial ((),())).1)
  for n in ks do
    r := drive tick n r
    IO.println (summary kind r.1 (r.2.map projectState))
where defaultScore : Scores := {}

def compareRuns (p q : Nat) (ks : List Nat) : IO Unit := do
  report "paired" decodeCursor startCode ((programBody p q).emit []) ks
  for limit in [none,some 3,some 4] do
    let k := generate p q limit
    report (if let some n := limit then s!"limit{n}" else "scalar") id k.initial k.tick ks

end StreamBlocks

def main : IO Unit := do
  for (p,q) in [(2,3),(2,4),(1,0),(9,11)] do
    IO.println s!"trial {p} {q}"
    StreamBlocks.compareRuns p q [0,6,0,1,4,1,32]
