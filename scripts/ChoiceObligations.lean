import Examples.UniformChoices

open SquareKit.NamedChoices SquareKit.GuardedChoices SquareKit.FlagPacket FirstOrderCompiler

private def reject (msg : String) : IO UInt32 := do
  IO.eprintln msg
  return 1

private def inspectRun (src : List String) (refute : Bool) (p : Family) (n v : Nat) : IO UInt32 := do
  unless v < p.size n do return ← reject s!"token 6: input {v} outside Fin {p.size n}"
  match p.execute n v with
  | .ok (accepted, k, x) =>
    if refute then return ← reject "successful selection"
    for (key, b, u) in accepted do
      IO.println s!"accepted {key} = {u} : Fin {b}"
    IO.println s!"selected {x} : Fin {k}"
    return 0
  | .error msg =>
    let .failed accepted pos name bound value := p.inspect n v | return ← reject msg
    if refute then
      IO.println "import Examples.UniformChoices"
      IO.println "open SquareKit.NamedChoices"
      IO.println s!"theorem rejected : ¬ Uniform {reprStr src} (fun _ => True) := by"
      IO.println s!"  apply reject_at _ {n} {v} {reprStr accepted} {pos} ({reprStr name}) {bound} {value}"
      IO.println "  exact ⟨by decide, rfl⟩"
      return 0
    for (key, k, x) in accepted do
      IO.eprintln s!"accepted {key} = {x} : Fin {k}"
    return ← reject s!"token {pos}: {name.getD "return"} = {value} outside Fin {bound}"

/-- Evaluate with arithmetic expressions as the base carrier. Lean checks
the printed inequalities by conversion against the actual parsed source. -/
private def notationFor : {a b : Ty} → Prim a b → Val String a → Val String b
  | _, _, .zero, _ => "0"
  | _, _, .old .succ, x => s!"({x} + 1)"
  | _, _, .old .twice, x => s!"(2 * {x})"
  | _, _, .mux, (f, lo, hi) => s!"(if {f} = 0 then {lo} else {hi})"

private def render (x : Expr Args) := eval notationFor x (((), "n"), "v")

private def showGoals : Plan Args → List String
  | .last _ b v => [render v ++ " < " ++ render b]
  | .guard _ _ b v rest => (render v ++ " < " ++ render b) :: showGoals rest

private def emit (src : List String) (p : Family) : IO UInt32 := do
  let size := eval notationFor p.bound ((), "n")
  let goals := showGoals (requirements p.body Term.Sub.ident)
  IO.println "import Examples.UniformChoices"
  IO.println "open SquareKit.NamedChoices"
  IO.println s!"theorem admitted : Uniform {reprStr src} (fun _ => True) := by"
  IO.println "  apply (uniform_iff _ _).mpr"
  IO.println s!"  change ∀ n v : Nat, True → v < {size} →"
  IO.println ("    " ++ String.intercalate " ∧ " goals)
  IO.println "  intros"
  IO.println "  try split_ifs at *"
  IO.println "  all_goals omega"
  return 0

private def usage := "expected emit, at N V or refute N V followed by family"

def main : List String → IO UInt32
  | "emit" :: src =>
    match parseFamily src with
    | .ok p => emit src p
    | .error msg => reject msg
  | cmd :: a :: b :: src => do
    unless cmd == "at" || cmd == "refute" do return ← reject usage
    let some n := a.toNat? | return ← reject "expected natural input"
    let some v := b.toNat? | return ← reject "expected natural argument"
    match parseFamily src with
    | .ok p => inspectRun src (cmd == "refute") p n v
    | .error msg => reject msg
  | _ => reject usage
