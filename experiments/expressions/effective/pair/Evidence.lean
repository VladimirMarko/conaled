import Lean
open Lean Elab Command

elab "#selection " name:ident " for " base:ident : command => do
  let env ← getEnv
  let n ← resolveGlobalConstNoOverload name
  let b ← resolveGlobalConstNoOverload base
  let some (.defnInfo info) := env.find? n | throwError "need definition"
  let choice := (((Compiler.CSimp.ext.getState env).map.find? b).map (·.toDeclName)).getD b
  let final := (Compiler.getImplementedBy? env choice).getD choice
  IO.println s!"FACT {n} {b} {choice} {final} {info.value}"
