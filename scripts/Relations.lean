import Examples.RelationReplay

open SquareKit.FiniteTheory
open SquareKit.FiniteTheory.Comparison

private def verdict (ok : Bool) := if ok then "ok" else "failed"

open FirstOrderCompiler

private def inputs (n : Nat) : (a : Arity) → List (Val (Value n) a.input × String)
  | .nullary => [((), "()")]
  | .unary => (List.finRange (n + 1)).map fun i => (i, toString i.val)
  | .binary =>
    let values := List.finRange (n + 1)
    values.flatMap fun i => values.map fun j => ((i, j), s!"({i.val},{j.val})")

private def accepts (L R : Site) (a : Grid) (arity : Arity)
    (x : Val (Value L.n) arity.input) (y : Val (Value R.n) arity.input) :
    Decidable (FirstOrderRelations.Related (Link.representation (edge L R a)) arity.input x y) := by
  cases arity with
  | nullary => exact isTrue trivial
  | unary => exact (inferInstance : DecidableRel (edge L R a)) x y
  | binary => exact inferInstanceAs (Decidable (edge L R a x.1 y.1 ∧ edge L R a x.2 y.2))

/-- Diagnostic only. A failed local law need not give a legal program input. -/
private def fault (L R : Site) (a : Grid) (s : Symbol) : String := Id.run do
  for (x, left) in inputs L.n s.arity do
    for (y, right) in inputs R.n s.arity do
      if let .isTrue _ := accepts L R a s.arity x y then
        let l := applyTable L.model s x
        let r := applyTable R.model s y
        unless edge L R a l r do
          return s!"failed at {left} ~ {right}: {l.val} !~ {r.val}"
  return "failed"

private def laws (ops : Vocabulary) (L R : Site) (a : Grid) : List String :=
  let checks := ops.map fun s =>
    let ok := decide (Link.Law (edge L R a) L.model R.model s)
    s!"{L.name} -> {R.name}: {s.name} {if ok then "ok" else fault L R a s}"
  let transport := verdict (decide (Transports L R a))
  checks ++ [s!"{L.name} -> {R.name}: all related targets legal for legal sources {transport} (independent)"]

private def middle (q : Comparison.Query) (M : Site) (a b : Grid) : String := Id.run do
  for z in List.finRange (M.n + 1) do
    for u in List.finRange (M.n + 1) do
      if Path.Bridge (L := q.left) (R := q.right) q.x q.v q.y q.w M a b z u then
        let r := run M.model q.term z u
        return s!"{M.name} input {z.val} {u.val}, result {r.val}"
  if q.path.relates q.x q.y ∧ q.path.relates q.v q.w then
    return s!"{M.name}: witnesses exist but no legal middle input"
  return s!"{M.name}: no intermediate witness"

private def report (q : Comparison.Query) : String :=
  let range := fun (L : Site) =>
    let ok := decide (Closed L.limit L.model q.term)
    s!"{L.name}: range {verdict ok}"
  let checks := match q.path with
    | .direct a => laws q.vocabulary q.left q.right a
    | .through M a b =>
      laws q.vocabulary q.left M a ++ laws q.vocabulary M q.right b ++
        [range M, middle q M a b]
  let left := run q.left.model q.term q.x q.v
  let right := run q.right.model q.term q.y q.w
  let mark := if q.path.relates left right then "~" else "!~"
  String.intercalate "\n" (checks ++ [range q.left, range q.right,
    s!"{q.left.name}: input {verdict (decide (q.v.val < q.left.limit q.x))}",
    s!"{q.right.name}: input {verdict (decide (q.w.val < q.right.limit q.y))}",
    s!"related inputs via legal route {verdict (decide (q.path.Admits q.x q.v q.y q.w))}",
    s!"{q.left.name} {left.val} {mark} {q.right.name} {right.val}"])

private def render : Claim → String
  | .absent => "(.absent)"
  | .blocked => "(.blocked)"
  | .counter l r => s!"(.counter {l} {r})"
  | .success l r => s!"(.success {l} {r})"

private def command (path src : String) (args : List String) : Except String String := do
  let [mode, route, program, x, v, y, w] := args
    | throw "expected check/emit/refute/missing ROUTE PROGRAM X V Y W"
  let s := Sample.mk (← number x) (← number v) (← number y) (← number w)
  let q ← Comparison.request src route program s
  let c ← match mode with
    | "missing" => pure (if q.Related then Claim.blocked else Claim.absent)
    | "refute" => pure (Claim.counter q.first.val q.second.val)
    | "emit" | "check" => pure (Claim.success q.first.val q.second.val)
    | _ => throw "expected check/emit/refute/missing"
  unless q.Checks c do throw (report q)
  if mode = "check" then return report q
  let inputs := s!"⟨{s.x}, {s.v}, {s.y}, {s.w}⟩"
  let spec := s!"source {reprStr route} {reprStr program} {inputs} {render c}"
  let header := ["import Examples.RelationReplay", "open SquareKit.FiniteTheory.Comparison",
    s!"def source : String := {reprStr src}",
    s!"example : source = (include_str {reprStr path}) := rfl"]
  return String.intercalate "\n" <| header ++ ((report q).splitOn "\n").map ("-- " ++ ·) ++
    [s!"theorem verified : Verified {spec} :=", "  verify _ _ _ _ _ (by decide +kernel)"]

def main (args : List String) : IO UInt32 := do
  let path :: rest := args | IO.eprintln "expected source file"; return 1
  let src ← IO.FS.readFile path
  match command (← IO.FS.realPath path).toString src rest with
  | .ok text => IO.println text; return 0
  | .error msg => IO.eprintln msg; return 1
