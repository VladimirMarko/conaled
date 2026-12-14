import Examples.TheorySource

/-! Untrusted source generation for script and shared-path replay.
The generated consumer separately includes the live file. -/
namespace SquareKit.FiniteTheory.ReplayText

inductive Mode where
  | lines | inlineText | reuse
  deriving BEq

def header := "import Examples.CharacterSource\n" ++
  "open SquareKit.FiniteTheory SquareKit.FiniteTheory.Script\n"

def block (name text : String) (file : Option String := none) :=
  let input := match file with
    | none => reprStr text
    | some path => s!"include_str {reprStr path}"
  s!"namespace {name}\n" ++
  s!"def input := {input}\n" ++
  s!"def data : List Row := {reprStr (rows text)}\n" ++
  s!"noncomputable def characters : List Char := {reprStr text.toList}\n" ++
  "theorem literal : input = String.ofList characters := by literal_text\n" ++
  "theorem read : rows input = data := by\n" ++
  "  rw [literal]\n  unfold rows\n  rw [String.toList_ofList]\n  decide +kernel\n" ++
  "theorem current (text : String) (same : text = input) : rows text = data :=\n" ++
  "  (congrArg rows same).trans read\n" ++
  s!"end {name}"

def agreement (name file : String) := s!"({name}.current {file} (by literal_text))"

end SquareKit.FiniteTheory.ReplayText
