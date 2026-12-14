import SlotComparison
open HistoryCompiler FirstOrderCompiler

def elapsed (f : (n : Nat) → Fin n → Var (ctx n) .base) (d : Nat) : IO (Nat × Nat) := do
  let start ← IO.monoNanosNow
  let size := (StackMachine.retain (Term.var (Prim := Op) (f (d+1) (Fin.last d))) []).instructions
  let stop ← IO.monoNanosNow
  return (size, (stop-start)/1000)

def main : IO Unit := do
  for d in [8,12,16,18] do
    let (n, t) ← elapsed previous d
    let (m, u) ← elapsed slot d
    unless n = m do throw (IO.userError "instruction count changed")
    IO.println s!"depth {d} sites {n} previous {t} us direct {u} us"
