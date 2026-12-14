import Discovery

/-! Only the suggestion stage has access to the search implementation. -/
set_option autoImplicit false
set_option warningAsError true
namespace Suggest
open Discovery Recipe

def route (head tail : String) : Rule String :=
  ⟨"position", text head ++ need "simulation" ++ text " " ++ need "size" ++
    text " rotation " ++ need "loaded" ++ text tail⟩

def selected := route "execute_selected _ " ""
def extensional := route "Fin.ext (execute_related _ " ").2"

def common : List (Rule String) :=
  [⟨"simulation", text "(symmetric_correct Nat)"⟩, ⟨"loaded", text "(load_related l d)"⟩]

def full := common ++ [⟨"size", text "admissible"⟩]

def first := request ([selected, extensional] ++ full) 2 "position"
def second := request ([extensional, selected] ++ full) 2 "position"

example : first.used = ["position", "simulation", "size", "loaded"] ∧
    first.used = second.used ∧ first.missing = [] ∧ second.missing = [] :=
  ⟨rfl,rfl,rfl,rfl⟩

def residual := request ([selected, extensional] ++ common) 2 "position"
example : residual.missing = ["size"] := rfl

def header := "import Request\nopen Examples.NamedCursor Examples.SemanticTypeExtension ReplayRequest\n" ++
  "open Sequences.AbstractFIFO Sequences.AbstractFIFO.CursorExtension\nnamespace Submission\n"

def submit (name goal input body : String) :=
  s!"theorem {name} : Position {goal} := fun l => let d := {input}; {body}\n"

def emit (out : System.FilePath) : IO Unit := do
  IO.println s!"residual {residual.missing} in {residual.term}"
  IO.FS.writeFile (out / "Submitted.lean") (header ++
    submit "original" "sample" "sample" first.term ++
    submit "reordered" "sample" "sample" second.term ++
    submit "shadow" "sample" "sample" ("let d := id d; " ++ first.term) ++
    submit "changed" "other" "other" first.term ++
    "end Submission\n")
  IO.FS.writeFile (out / "WrongInput.lean") (header ++
    submit "wrong" "sample" "other" first.term ++ "end Submission\n")

end Suggest

def main (args : List String) : IO Unit := do
  let [out] := args | throw (IO.userError "expected output directory")
  Suggest.emit out
