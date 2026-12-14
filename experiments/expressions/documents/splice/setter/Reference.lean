import Applications.Stack.WordCode

/-! Independent specification and controls for the splice experiment. -/
namespace SpliceReference

abbrev Word := List Bool
abbrev Doc := Word × Word
abbrev Action := Doc → Doc

def splice (p q : Action) (d : Doc) : Doc := ((p d).1, (q d).2)

theorem diagonal (p : Action) (d : Doc) : splice p p d = p d := rfl

-- Copy the heading to both fields, then extend only the heading.
def leftPass (d : Doc) : Doc := (d.1 ++ [true], d.1)

-- Copy the body to both fields, then extend only the body.
def rightPass (d : Doc) : Doc := (d.2, d.2 ++ [false])

def chosen := splice leftPass rightPass
def expected (d : Doc) : Doc := (d.1 ++ [true], d.2 ++ [false])
theorem meaning (d : Doc) : chosen d = expected d := rfl

-- Plausible mistake. Keep the first result's heading but let the
-- second edit see the whole first result, as in a sequential fold.
def threaded (p q : Action) (d : Doc) : Doc := ((p d).1, (q (p d)).2)

def sample : Doc := ([true,false], [true,false])
def witness : Doc := ([true,false], [false,true])

theorem misleading : chosen sample = ([true,false,true], [true,false,false]) ∧
    threaded leftPass rightPass sample = chosen sample :=
  ⟨meaning sample, rfl⟩

theorem separates : chosen witness = ([true,false,true], [false,true,false]) ∧
    threaded leftPass rightPass witness = ([true,false,true], [true,false,false]) ∧
    threaded leftPass rightPass witness ≠ chosen witness :=
  ⟨meaning witness, rfl, by decide⟩

-- Dropping the copies works for this selected result on every input.
-- Testing an additional edit lets a reviewer observe a different dependency.
def extendLeft (d : Doc) : Doc := (d.1 ++ [true], d.2)
def extendRight (d : Doc) : Doc := (d.1, d.2 ++ [false])
theorem sameResult (d : Doc) : splice extendLeft extendRight d = chosen d := rfl

-- A serial implementation can also feed the wrong argument in the opposite
-- direction. On this nested program the inner splice is correct even on
-- unequal inputs, so only the outer call is being tested.
def opposite (p q : Action) (d : Doc) : Doc := ((p (q d)).1, (q d).2)
theorem nested :
    splice chosen rightPass ([], [true]) = ([true], [true,false]) ∧
    opposite chosen rightPass ([], [true]) ≠ splice chosen rightPass ([], [true]) ∧
    splice chosen rightPass ([], [true]) ≠ threaded chosen rightPass ([], [true]) :=
  ⟨rfl, by decide, by decide⟩

open FirstOrderCompiler
open StackMachine.WordCode (Mark)
def pageTy := Ty.prod .base .base
def code : Term (Mark Bool) [pageTy] pageTy :=
  .pair (.prim (.add true) (.fst (.var .here))) (.prim (.add false) (.snd (.var .here)))

theorem compiled (d : Doc) {s} (z : StackMachine.Stack Word s) :
    StackMachine.WordCode.execute code ((),d) z = (chosen d,z) :=
  StackMachine.WordCode.execute_eq code ((),d) z

def run (d : Doc) : Doc × Word × Unit :=
  StackMachine.WordCode.execute code ((),d) (s := [.base]) ([false,true,true],())

theorem sample_run : run sample = (([true,false,true], [true,false,false]),[false,true,true],()) :=
  compiled sample (s := [.base]) _

theorem witness_run : run witness = (([true,false,true], [false,true,false]),[false,true,true],()) :=
  compiled witness (s := [.base]) _

end SpliceReference
