import Choice
open Lean AuthorSource

private def entries (path : String) : IO (List Entry) := do
  let some es := readFile (← IO.FS.readBinFile path)
    | throw (IO.userError s!"unreadable {path}")
  return es

def main (args : List String) : IO Unit := do
  let short :: full :: dir :: refs := args | throw (IO.userError "expected draft, expansion and project")
  let ss ← entries short
  let es ← entries full
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Examples.ExpressionLibrary}] {}
  searchPathRef.modify (fun path => dir :: path)
  let live ← importModules #[{module := `Project}] {}
  if let some x := inspect base.find? live.find? ss es then
    throw (IO.userError s!"expansion mismatch at {x}")
  for ref in refs do
    let expected ← entries ref
    if let some x := firstError base.find? live.find? [] expected then
      throw (IO.userError s!"reference mismatch at {x}")
    unless es == expected do
      throw (IO.userError "reference differs in entries or names")
  IO.println s!"accepted {es.length} entries"

namespace AuthorSource

/-- Actual value of a named declaration in a captured environment. -/
def installed (env : Snapshot) (name : String) :=
  (env (.str `AuthorText ("user_" ++ name))).bind (·.value? true)

private theorem compare_bodies {base proposal ordinary g es x ty t}
    (hp : Corresponds base proposal g es) (ho : Corresponds base ordinary g es)
    (mem : Entry.declare x true ty (some t) ∈ es) :
    ∃ a b, installed proposal x = some a ∧ installed ordinary x = some b ∧
      SquareKit.Internal.CoreSyntax.Expr.ofLean a = SquareKit.Internal.CoreSyntax.Expr.ofLean b := by
  induction hp with
  | nil => contradiction
  | cons _ acc _ ih =>
    cases ho with
    | cons _ other rest =>
      rcases List.mem_cons.mp mem with rfl | later
      · obtain ⟨a, ha, _, _, v, hv, av⟩ := acc
        obtain ⟨b, hb, _, _, w, hw, bw⟩ := other
        exact ⟨v, w,
          (congrArg (fun v : Option Lean.ConstantInfo => v.bind (·.value? true)) ha).trans hv,
          (congrArg (fun v : Option Lean.ConstantInfo => v.bind (·.value? true)) hb).trans hw,
          Reflects.unique av bw⟩
      · exact ih rest later

/-- The assisted proposal and the ordinary build must implement the same
explicit proof choices, even if Lean would also accept another witness. -/
theorem same_proof {base proposal ordinary draft full x ty t}
    (hp : inspect base proposal draft full = none)
    (ho : inspect base ordinary draft full = none)
    (mem : Entry.declare x true ty (some t) ∈ full) :
    Expansion draft full ∧ ∃ a b, installed proposal x = some a ∧ installed ordinary x = some b ∧
      SquareKit.Internal.CoreSyntax.Expr.ofLean a = SquareKit.Internal.CoreSyntax.Expr.ofLean b :=
  ⟨(inspect_sound hp).1, compare_bodies (inspect_sound hp).2 (inspect_sound ho).2 mem⟩

end AuthorSource

#print axioms AuthorSource.same_proof
