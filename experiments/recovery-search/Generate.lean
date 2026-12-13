import Rules

/-! Replace just the requested bodies of the frozen clients.
Run from the repository root with a new output directory. -/
set_option autoImplicit false
set_option warningAsError true
open Discovery Recipe Sums

private def solve (rules : Inventory) (goal : String) : IO String := do
  let x := request rules 10 goal
  IO.println s!"{goal} uses {x.used}, missing {x.missing}"
  unless x.missing.isEmpty do throw (IO.userError s!"incomplete request for {goal}")
  return x.term

/-- Fixture adapter for these pinned, blank-line-separated declarations.
Each selected body has no internal assignments. Reject missing or ambiguous names. -/
private def fill (source : String) (rules : Inventory) (goals : List (String × String)) :
    IO String := do
  let mut blocks := (source.replace "\nend " "\n\nend ").splitOn "\n\n"
  for (name, goal) in goals do
    let isTarget := fun (s : String) =>
      s.contains ("theorem " ++ name ++ " ") || s.contains ("def " ++ name ++ " ")
    let [block] := blocks.filter isTarget | throw (IO.userError s!"expected one declaration {name}")
    let pieces := block.splitOn " :="
    unless pieces.length > 1 do throw (IO.userError s!"no body {name}")
    let header := String.intercalate " :=" pieces.dropLast
    let body ← solve rules goal
    let result := header ++ " :=\n  " ++ (body.replace "\n" "\n  ")
    blocks := blocks.map fun s => if isTarget s then result else s
  return String.intercalate "\n\n" blocks

private def inspectTerms (names : List String) : String :=
  String.join (names.map fun n =>
    "\nset_option pp.universes true in\nset_option pp.explicit true in\n#print " ++ n ++ "\n")

private def same (names : List String) := names.map fun n => (n, n)

def main (args : List String) : IO Unit := do
  let [out] := args | throw (IO.userError "expected output directory")
  let dst : System.FilePath := out
  IO.FS.createDir dst
  let sum := "experiments/sum-recovery/"
  let src ← IO.FS.readFile (sum ++ "Native.lean")
  let [left, right] := src.splitOn "namespace CartesianTrial\nopen SquareKit.Cubical.Cartesian\n" |
    throw (IO.userError "cannot separate native fixtures")
  let goals := same ["comparison", "identity", "paste", "code_twice", "both"] ++ [("changed", "recovery")]
  let dm ← fill left (rules ++ localInputs none) goals
  let cart ← fill right (rules ++ localInputs (some "r")) goals
  IO.FS.writeFile (dst / "DerivedNative.lean")
    (dm ++ "namespace CartesianTrial\nopen SquareKit.Cubical.Cartesian\n" ++ cart ++
     inspectTerms ["PresheafTrial.comparison", "PresheafTrial.changed", "CartesianTrial.changed"])
  let source ← IO.FS.readFile (sum ++ "Mixed.lean")
  let targets := same ["twice", "unit"] ++ [("using_pre", "recovery")]
  IO.FS.writeFile (dst / "DerivedMixed.lean")
    ((← fill source (withLocal "h") targets) ++ inspectTerms ["MixedTrial.using_pre", "MixedTrial.twice"])
  let replacement := expandedPatch :: withLocal "h"
  let variant ← fill source replacement targets
  let specialized ← solve generic "specialize"
  unless variant.contains "#check twice sigmaLocal" do throw (IO.userError "missing specialization")
  IO.FS.writeFile (dst / "Alternative.lean")
    (variant.replace "#check twice sigmaLocal" ("#check " ++ specialized))
  let pending ← IO.FS.readFile "experiments/recovery-search/Pending.lean"
  let input := partialInput ++ [⟨"patch recovery", text "hp"⟩]
  let classified ← fill pending withoutPatch (same ["filled"])
  let weaker ← fill classified partialInput [("composition", "composition")]
  IO.FS.writeFile (dst / "DerivedPending.lean") (← fill weaker input [("upgrade", "recovery")])
  for (rules, goal) in [(partialInput, "recovery"), (weak, "selected"), (weak, "whole")] do
    let x := request rules 10 goal
    IO.println s!"{goal} needs {x.missing}"
    if x.missing.isEmpty then throw (IO.userError s!"unexpected success {goal}")

  -- Pin the type and law before trying three different orders of the rules.
  for (file, first) in [("BadType", "Nat.succ"), ("BadLaw", "Prod.snd"), ("Good", "Prod.fst")] do
    let map ← solve [⟨"projection", text first⟩, ⟨"projection", text "Prod.fst"⟩] "projection"
    IO.FS.writeFile (dst / (file ++ ".lean"))
      ("def candidate : Nat × Nat → Nat := " ++ map ++
       "\nexample (x y : Nat) : candidate (x, y) = x := rfl\n")
