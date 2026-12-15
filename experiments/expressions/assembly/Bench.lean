import Examples.WordNetwork
import Binary
import Examples.StackAssembly
import Lean.Util.NumObjs
namespace StackMachine.Assembly.Example
open FirstOrderCompiler Support.Example

def op := @interpret Nat.add

abbrev Block := Program SmallOp (context [.base]) [.base] .base [.base]

def length : Program SmallOp a s b u → Nat → Nat
  | .nil, n => n
  | .cons _ q, n => length q (n+1)

theorem length_eq (p : Program SmallOp a s b u) (n : Nat) : length p n = p.instructions + n := by
  induction p generalizing n with
  | nil => exact (Nat.zero_add n).symm
  | cons _ _ ih => rw [length,ih,Program.instructions]; omega

def probe (mode : String) (make : Unit → Block) (expected size : Nat) : IO Unit := do
  let start ← IO.monoNanosNow
  let p := make ()
  let ready ← IO.monoNanosNow
  let result := run op p (((),1),(42,()))
  let done ← IO.monoNanosNow
  unless length p 0 == size do throw (IO.userError "instruction count mismatch")
  unless result.1 == expected && result.2.1 == 42 do throw (IO.userError "execution mismatch")
  IO.println s!"{mode} {ready-start} {done-ready}"

def bench (label : String) (t : T) (expected : Nat) (slow := true) : IO Unit := do
  let start ← IO.monoNanosNow
  let w := estimate t
  let done ← IO.monoNanosNow
  IO.println s!"{label} {walk t} {w.size} {w.visits} {done-start}"
  if slow then probe "stock" (fun _ => compileCode t _) expected w.size
  probe "suffix" (fun _ => emit t _) expected w.size
  probe "realize" (fun _ => (realize op t).value _) expected w.size

#eval show IO Unit from do
  for n in [8,32,128,256] do
    bench s!"skew {n}" (skew n) (n+1)
    probe "loop" (fun _ => repeatLeft n .nil) (n+1) (9*n+1)
    bench s!"shared {n}" (shared n) (2^n)
  for n in [4,7,9,12] do bench s!"tree {n}" (tree n) (2^n)
  bench "shared 2048" (shared 2048) (2^2048) false
  for n in [12,64,256] do
    let c := Support.compact policy (withDead n) (admitted n)
    bench s!"compact {n}" c (2^n)

open Lean in
run_cmd do
  for name in [``preserves,``emit_eq,``emit_code,``measured,``realize_eq,``Meter.work_eq,
      ``output_size,``shared_work,``balanced_work,``popped] do
    let some info := (← getEnv).find? name | throwError "missing {name}"
    let some body := info.value? true | throwError "missing body {name}"
    let ty ← info.type.numObjs
    let size ← body.numObjs
    logInfo m!"{name} {ty} {size}"

end StackMachine.Assembly.Example

namespace StackMachine.Assembly.Example
open SquareKit.Author

/-- The same store and output reference, including any saved references. -/
theorem network (c : BinaryCode) (s : Tail) (z : Stack Nat s) :
    Evolving.execute Wiring.emit (emit c s) Wiring.start
      (((), .inl 0, .inl 1), Wiring.mapStack Sum.inl s z) = Wiring.build c s z := by
  rw [emit_code]
  rfl

@[noinline] def record (c : BinaryCode) (expected : Nat) : IO Unit := do
  let work := estimate c
  let start ← IO.monoNanosNow
  let p := emit c []
  let ready ← IO.monoNanosNow
  let net := Evolving.execute Wiring.emit p Wiring.start (((), .inl 0, .inl 1), ())
  let done ← IO.monoNanosNow
  unless net.1.count == expected do throw (IO.userError "gate count mismatch")
  IO.println s!"network {net.1.count} {work.size} {work.visits} {ready-start} {done-ready}"

#eval record (ScopedSharing.Fast.emitFast 16) 114
#eval record (ScopedSharing.emit false 16 ScopedSharing.nested) 290
end StackMachine.Assembly.Example
