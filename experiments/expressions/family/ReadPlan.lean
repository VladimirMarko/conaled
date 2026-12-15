import Reader
import Wiring
import Family

namespace ScopedFamily
open AuthorSource

private structure Definition where
  name : Lean.Name
  type : E
  body : E

private abbrev Table := List Definition

private def collect : Globals → List Entry → Except String Table
  | _, [] => pure []
  | g, e :: es => do
    let ds ← collect (e.key :: g) es
    match e with
    | .declare x false ty (some t) =>
      let some a := resolve g [] ty | throw s!"{x} type"
      let some b := resolve g [] t | throw s!"{x} body"
      return ⟨e.key.2, a, b⟩ :: ds
    | _ => return ds

private def getDef (ds : Table) (x : Lean.Name) : Except String Definition := do
  let some d := ds.find? (·.name == x) | throw s!"expected definition {x}"
  return d

private def user (x : String) : E := .const (.str `AuthorText ("user_" ++ x)) []
private def author (x : String) : E := .const (.str `SquareKit.Author x) []

private def context : Nat → E
  | 0 => author "Letter"
  | n+1 => .app (user "More") (context n)

private def program (ds : Table) : Nat → (n : Nat) → String → E → Except String (Tree n)
  | 0, _, path, _ => throw s!"{path} exceeded program depth"
  | fuel+1, n, path, e =>
    match e with
    | .const name [] => do
      let d ← getDef ds name
      unless d.type = .app (user "Expr") (context n) ∨ (n = 0 ∧ d.type = user "Term") do
        throw s!"{path} expected scope {n} at {name}"
      program ds fuel n s!"{path}/{name}" d.body
    | .app (.app (.app op v) x) y => do
      unless v = context n do throw s!"{path} expected scope {n}"
      if op = user "cat" then
        return .cat (← program ds fuel n (path ++ "/left") x)
          (← program ds fuel n (path ++ "/right") y)
      if op = user "local" then
        return .bind (← program ds fuel n (path ++ "/seed") x)
          (← program ds fuel (n+1) (path ++ "/body") y)
      throw s!"{path} expected cat or local"
    | _ =>
      match n with
      | 0 => do
        if e = .app (.app (user "ref") (author "Letter")) (author "red") then
          return .input false
        if e = .app (.app (user "ref") (author "Letter")) (author "blue") then
          return .input true
        throw s!"{path} expected input"
      | k+1 => do
        if e = .app (user "here") (context k) then return .here
        let .app p t := e | throw s!"{path} expected here or outer"
        unless p = .app (user "outer") (context k) do throw s!"{path} expected outer"
        return .outer (← program ds fuel k (path ++ "/outer") t)

/-- Isolate the blue branch, keeping the full outer definition for comparison. -/
private def actionParts : E → Except String (E × E)
  | .lam a (.lam b (.lam c (.app h (.lam d t)))) =>
    pure (.lam a (.lam b (.lam c (.app h (.lam d (.bvar 1))))), t)
  | _ => throw "action expected split and blue lambda"

private def helperParts : E → Except String (E × E)
  | .lam a (.lam b (.lam c (.lam d t))) =>
    pure (.lam a (.lam b (.lam c (.lam d (.bvar 0)))), t)
  | _ => throw "expected four helper parameters"

/-- In the main branch the four indices denote p, a, f, A.
Inside a helper they denote r, p, f, A. -/
private def recipe (ds : Table) (stage : Definition) :
    Nat → Option Recipe → String → E → Except String Recipe
  | 0, _, path, _ => throw s!"{path} exceeded recipe depth"
  | fuel+1, arg, path, e => do
    let p : E := .bvar (if arg.isSome then 1 else 0)
    if let some r := arg then
      if e = .bvar 0 then return r
    else
      if e = .app (.app p (user "lhs")) (.app (.app (user "ignore") (.bvar 3)) (.bvar 1)) then
        return .seed
    match e with
    | .app (.app (.bvar 2) l) r =>
      return .pair (← recipe ds stage fuel arg (path ++ "/left") l)
        (← recipe ds stage fuel arg (path ++ "/right") r)
    | .app (.app (.app (.app (.const name []) (.bvar 3)) (.bvar 2)) (.bvar 0)) x =>
      if arg.isSome then throw s!"{path} nested helper"
      let h ← getDef ds name
      let (head, body) ← helperParts h.body
      unless h.type = stage.type ∧ head = stage.body do throw s!"{path} helper {name} signature"
      let r ← recipe ds stage fuel none (path ++ "/argument") x
      recipe ds stage fuel (some r) s!"{path}/{name}" body
    | .app call (.app slot x) =>
      unless call = .app p (user "rhs") ∧ slot = .app (user "newSlot") (.bvar 3) do
        throw s!"{path} expected body at newSlot"
      return .body (← recipe ds stage fuel arg (path ++ "/body") x)
    | _ => throw s!"{path} expected seed, body, pair or helper argument"

private def interface (es : List Entry) : Except String (Table × Table × E) := do
  let some frozen := readFile interfaceText.toUTF8 | throw "interface syntax"
  let ref ← collect [] frozen
  let ds ← collect [] es
  for d in ref do
    if d.name != `AuthorText.user_stage then
      let found ← getDef ds d.name
      let head ← if d.name == `AuthorText.user_action then
          Prod.fst <$> actionParts found.body
        else pure found.body
      unless d.type = found.type ∧ d.body = head do throw s!"interface {d.name}"
  let (_, e) ← actionParts (← getDef ds `AuthorText.user_action).body
  return (ds, ref, e)

def select (es : List Entry) : Except String Plan := do
  let (ds, ref, e) ← interface es
  let r ← recipe ds (← getDef ref `AuthorText.user_stage) 128 none "action/blue" e
  let t ← program ds 128 0 "root" (user "example")
  return ⟨t, r⟩

/-- In the blue branch the indices refer to p, a, f and A. The body
function introduces one more slot for its argument. -/
private def invocation : E :=
  let seed : E := .app (.app (.bvar 0) (user "lhs")) (.app (.app (user "ignore") (.bvar 3)) (.bvar 1))
  let body : E := .lam (.bvar 3) (.app (.app (.bvar 1) (user "rhs"))
    (.app (.app (user "newSlot") (.bvar 4)) (.bvar 0)))
  .app (.app (.app (.app (user "active") (.bvar 3)) (.bvar 2)) seed) body

private def checkedDefinitions (es : List Entry) : Except String Table := do
  let (ds, _, e) ← interface es
  unless e = invocation do throw "action/blue expected active handler"
  unless es.any fun
    | .declare "activeLaw" true (.app (.ref "Natural") (.ref "active")) (some _) => true
    | _ => false
    do throw "expected explicit activeLaw"
  return ds

/-- Resolved author definitions after the same interface, invocation and
law checks as selectProgram. Keep references intact for graph consumers. -/
def programRows (es : List Entry) : Except String (List (Lean.Name × E × E)) := do
  return (← checkedDefinitions es).map fun d => (d.name,d.type,d.body)

def selectProgram (es : List Entry) : Except String (Tree 0) := do
  program (← checkedDefinitions es) 128 0 "root" (user "example")

def checkWith (pick : List Entry → Except String α) (base live : Snapshot)
    (bytes : ByteArray) : Except String α :=
  match readFile bytes with
  | none => .error "input"
  | some es =>
    match firstError base live [] es with
    | some x => .error ("declaration " ++ x)
    | none => pick es

theorem checkWith_sound {pick : List Entry → Except String α} {base live bytes p}
    (h : checkWith pick base live bytes = .ok p) :
    ∃ es, readFile bytes = some es ∧ Corresponds base live [] es ∧ pick es = .ok p := by
  unfold checkWith at h
  split at h
  · contradiction
  next es src =>
    split at h
    · contradiction
    next ok => exact ⟨es, src, firstError_sound ok, h⟩

def check := checkWith select

theorem check_sound {base live bytes p} (h : check base live bytes = .ok p) :
    ∃ es, readFile bytes = some es ∧ Corresponds base live [] es ∧ select es = .ok p :=
  checkWith_sound h

end ScopedFamily
