import Check

open Lean AuthorSource Occurrence SquareKit.Internal

def sites (p : String) : E → List String
  | .app a b => sites (p ++ "/f") a ++ sites (p ++ "/x") b
  | .lam a b | .all a b => sites (p ++ "/domain") a ++ sites (p ++ "/body") b
  | .const name us => [s!"{p} {name} {us}"]
  | _ => []

def inspectField (g : Globals) (r : Request) (label : String) (t : AuthorSource.Term)
    (actual : Lean.Expr) : IO Unit := do
  let some src := resolve g [] t | throw (IO.userError s!"{label} resolution")
  let some expected := r src | throw (IO.userError s!"{label} unsupported reconstruction")
  let some live := CoreSyntax.Expr.ofLean actual | throw (IO.userError s!"{label} unsupported term")
  unless checkTerm r g t actual do
    for a in sites label expected, b in sites label live do
      if a != b then throw (IO.userError s!"expected {a}, saw {b}")
    throw (IO.userError s!"{label} structure")
  for line in sites label live do
    if !line.endsWith " []" then IO.println line

def inspectFile (base live : Snapshot) (mode : String) (es : List Entry) : IO Unit := do
  let r : Request ← match mode with
    | "explicit" => pure explicit
    | "reconstruct" => pure (predict [] [])
    | "prior" => pure some
    | _ => throw (IO.userError "mode")
  let mut g := []
  for e in es do
    let (x,n) := e.key
    unless fresh g [] x do throw (IO.userError s!"duplicate {x}")
    match e with
    | .use _ =>
      let (target,us) := if mode == "explicit" then choice n (levels n) else (n,levels n)
      let some a := base target | throw (IO.userError s!"unknown {target}")
      let some b := live target | throw (IO.userError s!"missing {target}")
      unless pinned a b do throw (IO.userError s!"changed {target}")
      if mode != "reconstruct" && us.length != a.levelParams.length then
        throw (IO.userError s!"{x} universe arity")
    | .declare _ proof ty body =>
      let some a := live n | throw (IO.userError s!"missing {n}")
      unless supports proof n a do throw (IO.userError s!"header {n}")
      inspectField g r (x ++ "/type") ty a.type
      let some t := body | throw (IO.userError "need explicit proof")
      let some v := a.value? true | throw (IO.userError "no body")
      inspectField g r (x ++ "/value") t v
    g := (x,n) :: g
  if mode == "prior" then
    unless firstError base live [] es == none do throw (IO.userError "prior reader")
  IO.println s!"accepted {mode}"

def main (args : List String) : IO Unit := do
  let [source,dir,mode] := args | throw (IO.userError "arguments")
  let some es := readFile (← IO.FS.readBinFile source) | throw (IO.userError "parse")
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Library}] {}
  searchPathRef.modify (fun p => dir :: p)
  let live ← importModules #[{module := `Project}] {}
  inspectFile base.find? live.find? mode es
