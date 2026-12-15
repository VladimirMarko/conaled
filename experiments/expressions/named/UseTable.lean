import ReadPlan

namespace NamedRows
open AuthorSource Lean

inductive Node : Nat → Type where
  | use (id : Name) : Node n
  | input (blue : Bool) : Node 0
  | here : Node (n+1)
  | outer : Node n → Node (n+1)
  | cat : Node n → Node n → Node n
  | bind : Node n → Node (n+1) → Node n

structure Row where
  name : Name
  depth : Nat
  expr : Node depth

structure Edge where
  owner : Name
  path : String
  depth : Nat
  target : Name

def edges (owner : Name) : {n : Nat} → Node n → String → List Edge
  | n, .use id, p => [⟨owner,p,n,id⟩]
  | _, .input _, _ | _, .here, _ => []
  | _, .outer t, p => edges owner t (p ++ "/outer")
  | _, .cat x y, p => edges owner x (p ++ "/left") ++ edges owner y (p ++ "/right")
  | _, .bind x y, p => edges owner x (p ++ "/seed") ++ edges owner y (p ++ "/body")

def user (x : String) : E := .const (.str `AuthorText ("user_" ++ x)) []
def author (x : String) : E := .const (.str `SquareKit.Author x) []

def scope : Nat → E
  | 0 => author "Letter"
  | n+1 => .app (user "More") (scope n)

def read : Nat → (n : Nat) → String → E → Except String (Node n)
  | 0, _, p, _ => throw s!"{p} local depth"
  | fuel+1, n, p, e => do
    if let .const name [] := e then return .use name
    if let .app (.app (.app op v) x) y := e then
      unless v = scope n do throw s!"{p} context {n}"
      if op = user "cat" then
        return .cat (← read fuel n (p ++ "/left") x) (← read fuel n (p ++ "/right") y)
      if op = user "local" then
        return .bind (← read fuel n (p ++ "/seed") x) (← read fuel (n+1) (p ++ "/body") y)
      throw s!"{p} expected cat or local"
    match (dependent := true) n with
    | 0 => do
      if e = .app (.app (user "ref") (author "Letter")) (author "red") then return .input false
      if e = .app (.app (user "ref") (author "Letter")) (author "blue") then return .input true
      throw s!"{p} input"
    | k+1 => do
      if e = .app (user "here") (scope k) then return .here
      let .app f x := e | throw s!"{p} here or outer"
      unless f = .app (user "outer") (scope k) do throw s!"{p} expected outer"
      return .outer (← read fuel k (p ++ "/outer") x)

def root := `AuthorText.user_example

def select (es : List Entry) : Except String (List Row) := do
  let mut pending : List Edge := [⟨root,"",0,root⟩]
  let mut done := []
  for (name,ty,body) in (← ScopedFamily.programRows es).reverse do
    let (uses,rest) := pending.partition (·.target == name)
    let first :: _ := uses | continue
    let n := first.depth
    for e in uses do
      unless n = e.depth ∧ (ty = .app (user "Expr") (scope n) ∨ (n = 0 ∧ ty = user "Term")) do
        throw s!"{e.owner}{e.path} expected scope {e.depth} at {name}"
    let x ← read 128 n name.toString body
    done := (⟨name,n,x⟩ : Row) :: done
    pending := edges name x "" ++ rest
  if let e :: _ := pending then throw s!"{e.owner}{e.path} unresolved {e.target}"
  return done

end NamedRows

namespace NamedRows
open Lean

def target : Name → Name
  | .str _ s => .str `SelectedRows s
  | _ => `SelectedRows.invalid

def term : {n : Nat} → Node n → String
  | _, .use id => (target id).toString
  | _, .input b => s!"(NamedTrial.input {b})"
  | k+1, .here => s!"(NamedTrial.here {k})"
  | k+1, .outer t => s!"(@NamedTrial.outer {k} _ {term t})"
  | n, .cat x y => s!"(@NamedTrial.cat {n} _ _ {term x} {term y})"
  | n, .bind x y => s!"(@NamedTrial.bind {n} _ _ {term x} {term y})"

def line (r : Row) :=
  s!"def {target r.name} : NamedTrial.Link {r.depth} {r.name} := {term r.expr}\n"

def handoff (rs : List Row) :=
  "import Link\nimport ReadPlan\n" ++ String.join (rs.map line) ++
  s!"def chosen : ScopedFamily.Tree 0 := {target root} |>.tree\n"

def body : {n : Nat} → Node n → Expr → String → Except String Unit
  | n, x, e, p => do
    match (dependent := true) x with
    | .use id => unless e == mkConst (target id) do throw s!"{p} expected {target id}"
    | .input b =>
      unless e == mkApp (mkConst `NamedTrial.input) (toExpr b) do throw s!"{p} input"
    | @Node.here k =>
      unless e == mkApp (mkConst `NamedTrial.here) (toExpr k) do throw s!"{p} here"
    | @Node.outer k t =>
      let .app (.app (.app (.const `NamedTrial.outer []) d) _) child := e | throw s!"{p} outer"
      unless d == toExpr k do throw s!"{p} depth"
      body t child (p ++ "/outer")
    | .cat x y =>
      let .app (.app (.app (.app (.app (.const `NamedTrial.cat []) d) _) _) a) b := e |
        throw s!"{p} cat"
      unless d == toExpr n do throw s!"{p} depth"
      body x a (p ++ "/left")
      body y b (p ++ "/right")
    | .bind x y =>
      let .app (.app (.app (.app (.app (.const `NamedTrial.bind []) d) _) _) a) b := e |
        throw s!"{p} bind"
      unless d == toExpr n do throw s!"{p} depth"
      body x a (p ++ "/seed")
      body y b (p ++ "/body")

/-- A consumer may wrap each named row. Check the wrapper before
checking the shared constructor and immediate-use representation. -/
def verifyWith (unwrap : Row → Nat → Expr → Except String Expr) (env : Environment) (rs : List Row) : Except String Unit := do
  for r in rs, id in [:rs.length] do
    let some (.defnInfo d) := env.find? (target r.name) | throw s!"missing {r.name}"
    unless d.type == mkApp2 (mkConst `NamedTrial.Link) (toExpr r.depth) (mkConst r.name) do
      throw s!"{r.name} type"
    body r.expr (← unwrap r id d.value) r.name.toString
  let some (.defnInfo d) := env.find? `chosen | throw "missing chosen"
  let .app (.app (.app (.const `NamedTrial.Link.tree []) depth) (.const `AuthorText.user_example [])) row := d.value |
    throw "chosen projection"
  unless depth == toExpr (0 : Nat) && row == mkConst (target root) do throw "chosen root"

def verify := verifyWith (fun _ _ e => .ok e)

end NamedRows
