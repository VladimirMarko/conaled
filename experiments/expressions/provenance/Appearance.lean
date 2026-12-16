import Examples.ExpressionLibrary
import Capture

/-! First visibility in a replay over preloaded modules, with the
observer's own module identity and synchronous elaboration. -/
open Lean Elab

namespace Explanation

structure Seen where
  command : Nat
  pos : Nat
  record : ConstantInfo
  cached : Bool

def capture (env : Environment) (n : Name) (i pos : Nat) : Option Seen := do
  let ci ← env.find? n
  let hit := (Meta.auxLemmasExt.getState env).lemmas.toList.any fun (_,v) => v.1 == n
  return ⟨i,pos,ci,hit⟩

def observe (env : Environment) (path : System.FilePath) (owner aux : Name) :
    IO (Seen × Seen) := do
  let text ← IO.FS.readFile path
  let ctx := Parser.mkInputContext text path.toString
  let (_, parserState, msgs) ← Parser.parseHeader ctx
  unless text.startsWith "import Examples.ExpressionLibrary\nset_option autoImplicit false\n" &&
      !msgs.hasErrors do throw <| IO.userError "unexpected header"
  if env.contains owner || env.contains aux then throw <| IO.userError "already present"
  let opts := Elab.async.set {} false
  let mut st : Frontend.State :=
    {commandState := Command.mkState env msgs opts, parserState, cmdPos := 0}
  let mut root : Option Seen := none
  let mut helper : Option Seen := none
  for i in [:1000] do
    let (done, after) ← (Frontend.processCommand.run {inputCtx := ctx}).run st
    if after.commandState.messages.hasErrors then throw <| IO.userError "replay failed"
    let cur := after.commandState.env
    if root.isNone then root := capture cur owner i after.cmdPos.byteIdx
    if helper.isNone then helper := capture cur aux i after.cmdPos.byteIdx
    st := after
    if done then
      unless after.commands.back?.any (·.isOfKind ``Parser.Command.eoi) do
        throw <| IO.userError "early terminal command"
      let some a := root | throw <| IO.userError "missing owner"
      let some b := helper | throw <| IO.userError "missing helper"
      return (a,b)
  throw <| IO.userError "command limit exceeded"

end Explanation
