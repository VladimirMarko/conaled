import Discovery

/-! User inventories for the observations of the sum experiment.
Names denote roles in a single local telescope. -/
set_option autoImplicit false
set_option warningAsError true
namespace Sums
open Discovery Recipe

abbrev Inventory := List (Rule String)
abbrev Part := Recipe String

def pair (x y : Part) := text "⟨" ++ x ++ text ", " ++ y ++ text "⟩"

def native : Inventory :=
  [⟨"comparison", text "Functor.isoWhiskerLeft " ++ need "elements" ++ text " " ++ need "decode"⟩,
   ⟨"elements", need "first" ++ text ".mapElements"⟩,
   ⟨"decode", need "family" ++ text ".decodeCodeIso"⟩,
   ⟨"code_twice", text "localFamilySystem.code_reindex_comp " ++ need "family" ++
      text " " ++ need "first" ++ text " " ++ need "second"⟩,
   ⟨"box base", text "(p ≫ " ++ need "first" ++ text ")"⟩,
   ⟨"box args", need "box base" ++ text " φ " ++ need "cap" ++ text "b"⟩,
   ⟨"original fill", need "family" ++ text ".decodeCodeIso_fill " ++ need "box args"⟩,
   ⟨"recovery", text "by\n  rw [decodedLocalFilling_reindex]\n  exact " ++ need "original fill"⟩,
   ⟨"identity", text "rfl"⟩, ⟨"paste", text "rfl"⟩, ⟨"both", pair (text "rfl") (text "HEq.rfl")⟩]

def localInputs (cap : Option String) : Inventory :=
  [⟨"family", text "(chosen A B)"⟩, ⟨"first", text "σ"⟩, ⟨"second", text "τ"⟩,
   ⟨"cap", text (cap.map (· ++ " ") |>.getD "")⟩]

def vertical (upper lower : String) : Part :=
  text "(" ++ need upper ++ text ".paste_vert " ++ need lower ++ text ")"

def mixed : Inventory :=
  [⟨"first square", vertical "g" "h"⟩, ⟨"second square", vertical "g'" "h'"⟩,
   ⟨"classified", text "(" ++ need "code" ++ text ".pre " ++ need "first square" ++ text ")"⟩,
   ⟨"composition", need "classified" ++ text ".recover"⟩,
   ⟨"patch", need "classified" ++ text ".patches"⟩,
   ⟨"recovery", pair (need "composition") (need "patch")⟩,
   ⟨"nested", text "(" ++ need "classified" ++ text ".pre " ++ need "second square" ++ text ")"⟩,
   ⟨"arguments", need "first square" ++ text " " ++ need "second square"⟩,
   ⟨"moved composition", need "nested" ++
      text ".recover.trans (Composition.pull_paste (P.sum R).lawful " ++ need "arguments" ++ text ")"⟩,
   ⟨"moved patch", need "nested" ++
      text ".patches.trans ((P.sum R).patch.pull_paste " ++ need "arguments" ++ text ")"⟩,
   ⟨"twice", pair (text "rfl") (pair (text "rfl") (pair (need "moved composition") (need "moved patch")))⟩,
   ⟨"unit", pair (text "Composition.pull_id _ e₀") (text "(P.sum R).patch.pull_id e₀")⟩]

def squares (base : String) : Inventory :=
  [⟨"h", text base⟩, ⟨"g", text "g"⟩, ⟨"h'", text "h'"⟩, ⟨"g'", text "g'"⟩]

/-- Competing rules for the same request. Local inputs determine the route. -/
def rules := native ++ mixed

def withLocal (base : String) : Inventory :=
  rules ++ squares base ++ [⟨"code", text "code"⟩]

/-- A display alone admits precomposition. Its local upgrade requires
the patch equation for exactly its own classifying square. -/
def partialInput : Inventory :=
  [⟨"code", text "(show LocalCode (P.sum R) Q from ⟨" ++ need "display" ++
    text ", " ++ need "patch recovery" ++ text "⟩)"⟩,
   ⟨"composition", text "(" ++ need "display" ++ text ".pre " ++ need "first square" ++ text ").recover"⟩,
   ⟨"display", text "d₀"⟩] ++ squares "h" ++
   rules.filter (fun rule => rule.goal != "composition")

/-- Replace the patch projection by horizontal pasting and transport. -/
def expandedPatch : Rule String :=
  ⟨"patch", text "(Q.patch.pull_paste " ++ need "code" ++ text ".square " ++
    need "first square" ++ text ").symm.trans\n    (congrArg (fun Z => Patching.pull Z " ++
    need "first square" ++ text ") " ++ need "code" ++ text ".patches)"⟩

def generic : Inventory :=
  [⟨"sum", text "(localSum " ++ need "parameters" ++ text ")"⟩,
   ⟨"parameters", text "local_bound local_bound decoderOps decoderOps"⟩,
   ⟨"specialize", text "twice " ++ need "sum"⟩]

def withoutPatch : Inventory :=
  [⟨"filled", text "(" ++ need "classification" ++ text ").pre " ++ need "square"⟩,
   ⟨"classification", text "classifyLocal " ++ need "small" ++ text " " ++ need "operations"⟩,
   ⟨"classification", text "classifyFilled " ++ need "small" ++ text " " ++ need "law"⟩,
   ⟨"small", text "small"⟩, ⟨"law", text "law"⟩, ⟨"square", text "s"⟩]

def weak : Inventory :=
  [⟨"projection", text "nerveProjection"⟩, ⟨"endpoints", text "endpoints.1"⟩,
   ⟨"selected", text "constantNerve " ++ need "choice"⟩,
   ⟨"whole", text "congrArg sectionFor " ++ need "choice equality"⟩]

end Sums
