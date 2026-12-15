import Growth

namespace ScopedSharing.Fast
open FirstOrderCompiler SquareKit.Author StackMachine

abbrev Sig := SquareKit.FiniteTheory.Op binarySig

def leftSize : {a b : Ty} → Sig a b → Val Nat a → Nat
  | _, _, .call name h, x => by
    have e : name = named 0 twoInputs := List.mem_singleton.mp h
    subst name
    exact x.1

def readCost : Instr Sig a s b t → Val Nat a → Nat
  | .primitive p, x => leftSize p x
  | _, _ => 0

/-- List append traverses its left input. Run on lengths to avoid materializing
the words. Structural moves cost zero under this particular convention. -/
def reads : Program Sig a s b t → Val Nat a × Stack Nat s → Nat
  | .nil, _ => 0
  | .cons i p, x => readCost i x.1 + reads p (runInstr (binaryMeaning Nat Nat.add) i x)

def stats (c : BinaryCode) : Nat × Nat × Nat × Nat :=
  let p := (compile (target _ (binaryMeaning Nat Nat.add)) c).code []
  let x := (((),1,1),())
  let r := Traversal.dispatch (binaryMeaning Nat Nat.add) p x
  (r.2,p.instructions,reads p x,r.1.1)

def bench (k : Nat) : IO Unit := do
  let eager := stats (emit false k nested)
  let quick := stats (emitFast k)
  unless eager.2.2.2 == quick.2.2.2 && quick.2.2.2 == size k k do
    throw (IO.userError "length mismatch")
  IO.println s!"{k} {eager} {quick}"

#eval [0,1,2,3,4,5,8,12,16].forM bench

/-- Include one traversal to force the emitted instruction stream. -/
def prepare (c : BinaryCode) : Nat :=
  ((compile (StackMachine.target _ (binaryMeaning Nat Nat.add)) c).code []).instructions

def sample (k : Nat) (build : Nat → BinaryCode) : IO Unit := do
  let start ← IO.monoNanosNow
  let n := prepare (build k)
  let stop ← IO.monoNanosNow
  IO.println s!"{k} {n} instructions, {stop - start} ns"

#eval show IO Unit from do
  for k in [4,8,12,16] do
    sample k (fun i => emit false i nested)
    sample k emitFast

end ScopedSharing.Fast
