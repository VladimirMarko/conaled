import ReadOne

/-! Synthetic records exercise the structural boundary independently of kernel typing. -/
namespace Auxiliary.Controls
open Lean AuthorSource

def scope : Globals := [("chosen", `chosen)]

def table (body : Lean.Expr) : Snapshot := fun n =>
  if n = `h then some (.thmInfo {
    name := `h, levelParams := [], type := .const `True [], value := body, all := [`h] })
  else none

def live := table (.const `chosen [])
def pair (x y : Name) : E := .app (.const x []) (.const y [])
def left : Permit := ⟨[.fn], `h⟩
def right : Permit := ⟨[.arg], `h⟩

example : follow scope live [left,right] (pair `h `h) = some (pair `chosen `chosen) := by decide +kernel
example : follow scope live [left] (pair `h `h) = some (pair `chosen `h) := by decide +kernel
example : follow scope live [left,left] (pair `h `h) = none := by decide +kernel

example : follow scope (table (.const `h [])) [left] (pair `h `h) = none := by decide +kernel
example : follow scope (table (.const `other [])) [left] (pair `h `h) = none := by decide +kernel
example : follow scope (table (.lit (.natVal 1))) [left] (pair `h `h) = none := by decide +kernel
example : follow (("explicit",`h) :: scope) live [left] (pair `h `h) = none := by decide +kernel
example : follow scope (fun _ => none) [left] (pair `h `h) = none := by decide +kernel

def variableBody : E := .lam (.const `A []) (.bvar 0)
def useAt (i : Nat) : E := .app (.const `h []) (.bvar i)
example : step `h variableBody (some (.const `A [])) (useAt 1) = none := by decide +kernel
example : step `h variableBody (some (.const `B [])) (useAt 0) = none := by decide +kernel
example : step `h variableBody (some (.const `A [])) (useAt 0) = some (.bvar 0) := by decide +kernel

end Auxiliary.Controls
