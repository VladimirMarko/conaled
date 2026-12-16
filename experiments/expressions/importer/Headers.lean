import Lean
import Ordered

/-! Read only local provider artifacts built by the disposable trial.
Reject split modules. The fixed toolchain supplies Init. -/

namespace Inspector
open Lean Installation.Ordered

def names := ["Ink","Linen","Paper","Desk"]

def read (shadow base : System.FilePath) (name : String) :
    IO (Bool × Installation.Ordered.Module 4) := do
  let path ← findOLean name.toName
  let early := shadow / (name ++ ".olean")
  let late := base / (name ++ ".olean")
  let first ← early.pathExists
  unless path == (if first then early else late) do
    throw (IO.userError "unexpected module location")
  let (d, _) ← readModuleData path
  if d.isModule then throw (IO.userError "unsupported split module")
  let mut deps := []
  for i in d.imports do
    let key := i.module.toString
    if key == "Init" then continue
    let j := names.idxOf key
    if h : j < 4 then
      deps := (⟨j,h⟩ : Fin 4) :: deps
    else
      throw (IO.userError "unrecognized import")
  return (first, ⟨deps.reverse,[name]⟩)

def capture (shadow base : System.FilePath) : IO Unit := do
  let table ← names.mapM (read shadow base)
  let cells : Evidence 4 := fun i => do
    let (first,m) ← table[i.val % 4]?
    if first && i.val ≥ 4 then return ← none
    return (if first || i.val ≥ 4 then some m else none)
  let some (t,some out) := load 3 cells 9 | throw (IO.userError "unsupported graph")
  IO.println (Json.compress (toJson
    (table.map (fun (b,m) => (b,m.imports.map Fin.val)), t.map (fun p => p.1.val),
     out.map (fun p => p.1.val))))

end Inspector

def main : List String → IO Unit
  | [shadow,base] => Inspector.capture shadow base
  | _ => throw (IO.userError "expected shadow and base paths")
