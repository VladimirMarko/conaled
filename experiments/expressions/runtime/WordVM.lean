namespace WordVM

abbrev Bits := List Bool

inductive Data where
  | unit
  | bits (xs : Bits)
  | pair (a b : Data)

inductive Instruction where
  | append | unit | dup | fst | snd | swap | push | pop
  deriving Repr, DecidableEq

abbrev State := Data × List Data

def step : Instruction → State → Option State
  | .append, (.pair (.bits x) (.bits y), s) => some (.bits (x ++ y), s)
  | .unit, (_, s) => some (.unit, s)
  | .dup, (a, s) => some (.pair a a, s)
  | .fst, (.pair a _, s) => some (a, s)
  | .snd, (.pair _ b, s) => some (b, s)
  | .swap, (.pair a b, s) => some (.pair b a, s)
  | .push, (.pair a b, s) => some (a, b :: s)
  | .pop, (a, b :: s) => some (.pair a b, s)
  | _, _ => none

def run : List Instruction → State → Option State
  | [], s => some s
  | i :: rest, s => (step i s).bind (run rest)

def request (code : List Instruction) (x y w : Bits) : Option (Bits × Bits) := do
  let start := Data.pair .unit (.pair (.bits x) (.bits y))
  let (.bits z, [.bits saved]) ← run code (start, [.bits w]) | none
  return (z, saved)

end WordVM
