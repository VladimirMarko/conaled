import Reader
open Lean AuthorSource

/-- Restrict suggestions to ordinary, already visible names and applications. -/
private def quoteArg (g : Globals) (xs : List String) : Expr → Except String String
  | .mdata _ e => quoteArg g xs e
  | .bvar i => do
    let some x := xs[i]? | throw "escaping variable"
    return x
  | .const n _ => do
    let some (x, _) := g.find? (·.2 == n) | throw s!"unavailable name {n}"
    return x
  | .app f a => return s!"({← quoteArg g xs f} {← quoteArg g xs a})"
  | _ => throw "unsupported argument"

/-- Read arguments in source order. Inspect checks the entire result separately. -/
private def collect (g : Globals) (xs : List String) (t : AuthorSource.Term) (value : Expr) :
    Except String (List String) :=
  match t, value.consumeMData with
  | .ref _, _ => pure []
  -- Explicit quantified arguments are fixed. The driver rejects guesses in them.
  | .all .., .forallE .. => pure []
  | .lam x _ b, .lam _ _ e _ => collect g (x :: xs) b e
  | .app f a, .app l r => do
    let before ← collect g xs f l
    if a == .ref "guess" then return before ++ [← quoteArg g xs r]
    return before ++ (← collect g xs a r)
  | _, _ => throw "unexpected elaboration"

def main (args : List String) : IO Unit := do
  let [input, dir] := args | throw (IO.userError "expected source and project directory")
  initSearchPath (← findSysroot)
  searchPathRef.modify (fun path => dir :: path)
  let live ← importModules #[{module := `Project}] {}
  let some entries := readFile (← IO.FS.readBinFile input) | throw (IO.userError "unreadable")
  let mut g : Globals := []
  for e in entries do
    if let .declare x true _ (some body) := e then
      let some value := (live.find? e.key.2).bind (·.value? true)
        | throw (IO.userError s!"missing {x}")
      match collect g [] body value with
      | .error why => throw (IO.userError s!"{x} {why}")
      | .ok fills => for arg in fills do IO.println arg
    g := e.key :: g
