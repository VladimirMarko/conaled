import Examples.SharedChoices

open SquareKit.NamedChoices SquareKit.GuardedChoices SquareKit.FlagPacket FirstOrderCompiler

private def reject (msg : String) : IO UInt32 := do
  IO.eprintln msg
  return 1

private inductive Action where
  | inspect
  | refute
  | refuteShared
  deriving BEq

private def inspectRun (src : List String) (action : Action)
    (p : Family) (n v : Nat) : IO UInt32 := do
  unless v < p.size n do return ← reject s!"token 6: input {v} outside Fin {p.size n}"
  match p.execute n v with
  | .ok (accepted, k, x) =>
    if action != .inspect then return ← reject "successful selection"
    for (key, b, u) in accepted do
      IO.println s!"accepted {key} = {u} : Fin {b}"
    IO.println s!"selected {x} : Fin {k}"
    return 0
  | .error msg =>
    let useShared := action == .refuteShared
    let t := if useShared then p.trace n v else p.inspect n v
    let .failed accepted pos name bound value := t | return ← reject msg
    if action != .inspect then
      IO.println (if useShared then "import Examples.SharedChoices" else "import Examples.UniformChoices")
      IO.println "open SquareKit.NamedChoices"
      IO.println s!"theorem rejected : ¬ Uniform {reprStr src} (fun _ => True) := by"
      IO.println s!"  apply reject_at _ {n} {v} {reprStr accepted} {pos} ({reprStr name}) {bound} {value}"
      if useShared then IO.println "  apply (failure_iff ..).mp"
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

private def showShared : {Γ : Ctx} → Program Γ → Val String (context Γ) → Nat → List String
  | _, .result _ b v, env, _ =>
    [s!"{eval notationFor v env} < {eval notationFor b env}"]
  | _, .bind v p, env, i =>
    let x := s!"u{i}"
    s!"∀ {x} : Nat, {x} = {eval notationFor v env} →" :: showShared p (env,x) (i+1)
  | _, .take _ _ b v p, env, i =>
    let x := s!"u{i}"
    s!"∀ {x} : Nat, {x} = {eval notationFor v env} → {x} < {eval notationFor b env} ∧" ::
      showShared p (env,x) (i+1)

private def shared (src : List String) (p : Family) : IO UInt32 := do
  let size := eval notationFor p.bound ((), "n")
  IO.println "import Examples.SharedChoices"
  IO.println "open SquareKit.NamedChoices"
  IO.println s!"theorem admitted : Uniform {reprStr src} (fun _ => True) := by"
  IO.println "  apply (shared_iff _ _).mpr"
  IO.println s!"  change ∀ n v : Nat, True → v < {size} →"
  for line in showShared p.body (((), "n"), "v") 0 do IO.println ("    " ++ line)
  IO.println "  grind"
  return 0

private def usage :=
  "expected emit, shared, at N V, refute N V or refute-shared N V followed by family"

def main : List String → IO UInt32
  | "shared" :: src =>
    match parseFamily src with
    | .ok p => shared src p
    | .error msg => reject msg
  | "emit" :: src =>
    match parseFamily src with
    | .ok p => emit src p
    | .error msg => reject msg
  | cmd :: a :: b :: src => do
    let action ← match cmd with
      | "at" => pure Action.inspect
      | "refute" => pure Action.refute
      | "refute-shared" => pure Action.refuteShared
      | _ => return ← reject usage
    let some n := a.toNat? | return ← reject "expected natural input"
    let some v := b.toNat? | return ← reject "expected natural argument"
    match parseFamily src with
    | .ok p => inspectRun src action p n v
    | .error msg => reject msg
  | _ => reject usage
