import Driver
import Independent
import Measure

set_option autoImplicit false
set_option warningAsError true

namespace StreamBlocks.Pull.Driver
open FirstOrderCompiler StackMachine
variable {s t : Ty}

def seeded (a b : Pair) (p q : Nat) (limit : Option Nat) : Offer :=
  ⟨{ twin p with start := a },{ twin q limit with start := b },keep⟩

def loc : PC → String
  | .boot => "boot"
  | .head => "head"
  | .body => "body"
  | .write => "write"
  | .back => "back"

def showOp : Instr → String
  | .init l => "INIT " ++ loc l
  | .check l => "CHECK " ++ loc l
  | .invoke l => "CALL " ++ loc l
  | .publish l => "PUBLISH " ++ loc l
  | .jump l => "JUMP " ++ loc l

def report (mode : String) (o : Object s t) (ns : List Nat) : IO Unit := do
  IO.println s!"object {mode} {o.calls.initial.instructions} {o.calls.tick.size}"
  IO.println (String.intercalate " " (listing literal o.calls.initial))
  IO.println (String.intercalate " " (display o.calls.tick))
  for pc in [PC.boot,.head,.body,.write,.back] do
    IO.println s!"{loc pc} {showOp (o.fetch pc)}"
  let mut state := start o 0
  let mut requests := ns
  for _ in [:ns.length + 1] do
    let some (xs,c) := state | throw (IO.userError "driver out of gas")
    let saved := (c.map (cells (layout s t))).getD []
    IO.println s!"{xs}|{saved}"
    if let n :: rest := requests then
      state := extend o state n
      requests := rest

def submit (row : String) : IO Unit := do
  let some (kind :: x :: y :: u :: v :: p :: q :: lim :: ns) :=
    (row.splitOn " ").mapM String.toNat? | throw (IO.userError "expected eight naturals and budgets")
  if kind > 1 then throw (IO.userError "unknown family")
  let k := if kind = 0 then seeded (x,y) (u,v) p q (if lim = 0 then none else some (lim-1))
           else changed (x,y) (u,v)
  report "full" (lower (generate k.base)) ns
  report "selected" (lower (generate k.selected)) ns

/-- Logical control deliberately installed without an executable implementation. -/
noncomputable def logical (n : Nat) :=
  start (lower (generate sample.selected)) n

end StreamBlocks.Pull.Driver
