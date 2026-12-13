import Discovery

/-! Derive the same selected observation as Examples.NamedCursor.transport.
Print ordinary Lean source that imports no discovery module. -/
set_option autoImplicit false
set_option warningAsError true
namespace CursorRecipe
open Discovery Recipe

def rules : List (Rule String) :=
  [⟨"selected", text "selected_transport " ++ need "size law" ++ text " (" ++ need "related" ++ text ")"⟩,
   ⟨"related", text "execute_related _ " ++ need "simulation" ++ text " " ++ need "size law" ++
     text " t (" ++ need "loaded" ++ text ")"⟩,
   ⟨"loaded", text "load_related l d"⟩,
   ⟨"simulation", text "(symmetric_correct Nat)"⟩]

def answer := request (rules ++ [⟨"size law", text "admissible"⟩]) 3 "selected"

example : answer.missing = [] := rfl
example : (request rules 3 "selected").missing = ["size law", "size law"] := rfl

end CursorRecipe

def main : IO Unit := do
  IO.println "import Examples.NamedCursor"
  IO.println "open Sequences.AbstractFIFO Sequences.AbstractFIFO.CursorExtension"
  IO.println "open Examples.SemanticTypeExtension Examples.NamedCursor"
  IO.println "example (t : Program Nat) (l : Layout) (d : Semantic) :"
  IO.println "    Fin.cast (congrArg (fun n => n+1) (admissible _ _"
  IO.println "      (execute_related _ (symmetric_correct Nat) admissible t (load_related l d)).1))"
  IO.println "      (compiled t l d).position = (reference t d).position :="
  IO.println ("  " ++ CursorRecipe.answer.term)
