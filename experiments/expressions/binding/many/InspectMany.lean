import Source
import Inspector

namespace SelectionTrial.Many
open Lean SquareKit.Author

private def named : List String → Lean.Expr → Bool
  | [], _ => true
  | x :: xs, .lam n _ b .default | x :: xs, .forallE n _ b .default =>
    n == Name.mkSimple ("user_" ++ x) && named xs b
  | _, _ => false

structure Policy where
  bytes : Bool := true
  binders : Bool := true
  projection : Bool := false

def inspect (names : Names) (p : Pick names.length) (stamp target : Name)
    (policy : Policy) : Elab.Command.CommandElabM Unit := do
  unless fresh names do throwError "invalid telescope"
  if policy.bytes then
    let .defnInfo bytes ← getConstInfo stamp | throwError "no source"
    unless bytes.value.equal (.lit (.strVal (hex (source names p)))) do
      throwError "source mismatch"
  checkImports
  let .defnInfo d ← getConstInfo target | throwError "expected definition"
  unless d.levelParams.isEmpty && agrees d.type (nest .all names.length number) do
    throwError "type mismatch"
  if policy.binders then
    let xs := names.flatMap fun a => [a.1,a.2]
    unless named xs d.value && named xs d.type do throwError "binder mismatch"
  let arg := selected (index p.1)
  match p.2 with
  | .parity =>
    unless agrees d.value (nest .lam names.length (.app (.const ``evenOdd []) arg)) do
      throwError "parity mismatch"
  | .value =>
    unless policy.projection do throwError "projection disabled"
    let body ← projectionArgument (2 * names.length) d.value
    unless agrees body (nest .lam names.length arg) do throwError "value mismatch"
  logInfo "matches selector"

end SelectionTrial.Many
