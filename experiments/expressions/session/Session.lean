import Lean
import Examples.ProjectEntry

namespace AuthorSession
open Lean

def verify (env : Environment) (root : String) (expected : List String) : Except String Unit := do
  let some (.defnInfo d) := env.find? root.toName | throw s!"missing {root}"
  let body := d.value
  unless expected.length == 5 && body.getAppFn == mkConst `AuthorProject.Entry.mk &&
      body.getAppNumArgs == 7 &&
      body.getAppArgs.toList.drop 2 == expected.map (fun n => mkConst n.toName) do
    throw s!"entry mismatch {root}"

abbrev Runner := List String → Except String String

def invoke (e : AuthorProject.Entry A B) : Runner := fun args =>
  match e.parse args with
  | .error why => .error why
  | .ok x => .ok (e.display (e.execute x))

/-- The logical output of a selected runner, before encoding and IO. -/
theorem invoke_ok (e : AuthorProject.Entry A B) (args : List String) (s : String)
    (ok : invoke e args = .ok s) :
    ∃ a b, e.parse args = .ok a ∧ e.execute a = b ∧ e.spec a b ∧ e.display b = s := by
  cases h : e.parse args with
  | error msg =>
    simp [invoke, h] at ok
  | ok a =>
    refine ⟨a, e.execute a, rfl, rfl, e.correct a, ?_⟩
    simpa [invoke, h] using ok

def decode (line : String) : Except String (List String) := do
  fromJson? (← Json.parse line)

def reply (table : List (String × Runner)) (line : String) : Except String String := do
  let args ← decode line
  let name :: inputs := args | throw "expected an entry"
  let some run := table.lookup name | throw s!"unknown entry {name}"
  run inputs

/-- On a decoded request, the first matching runner determines the guarantee. -/
theorem reply_ok (table : List (String × Runner)) (line name : String)
    (e : AuthorProject.Entry A B) (args : List String) (s : String)
    (decoded : decode line = Except.ok (name :: args))
    (selected : table.lookup name = some (invoke e)) (ok : reply table line = .ok s) :
    ∃ a b, e.parse args = .ok a ∧ e.execute a = b ∧ e.spec a b ∧ e.display b = s := by
  apply invoke_ok
  unfold reply at ok
  rw [decoded] at ok
  simp [bind, Except.bind, selected] at ok
  exact ok

def serve (table : List (String × Runner)) : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let answer := match reply table line with
      | .ok s => ["ok", s]
      | .error e => ["error", e]
    stdout.putStrLn (toJson answer).compress
    stdout.flush

end AuthorSession
