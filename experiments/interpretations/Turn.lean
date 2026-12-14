import Examples.InterpretationReplay

/-! Independent typed control for turn.maps. -/
set_option autoImplicit false
set_option warningAsError true
namespace TurnTrial
open SquareKit.FiniteTheory SquareKit.FiniteTheory.Translation FirstOrderCompiler

def source := include_str "turn.maps"
def tokens : List Row := [["op", "turn", "2"],
 ["op", "start", "0"],
 ["program", "move"],
 ["let", "z", "start"],
 ["let", "x", "turn:x:v"],
 ["return", "x"],
 ["middle"],
 ["op", "mix", "2"],
 ["op", "seed", "0"],
 ["image", "turn", "a", "b"],
 ["return", "mix:b:a"],
 ["image", "start"],
 ["return", "seed"],
 ["target"],
 ["op", "diff", "2"],
 ["op", "shift", "1"],
 ["op", "zero", "0"],
 ["image", "mix", "a", "b"],
 ["let", "t", "diff:a:b"],
 ["return", "shift:t"],
 ["image", "seed"],
 ["return", "zero"],
 ["size", "4"],
 ["model", "basic"],
 ["diff", "0", "3", "2", "1", "1", "0", "3", "2", "2", "1", "0", "3", "3", "2", "1", "0"],
 ["shift", "2", "3", "0", "1"],
 ["zero", "0"],
 ["model", "changed"],
 ["diff", "2", "1", "0", "3", "3", "2", "1", "0", "0", "3", "2", "1", "1", "0", "3", "2"],
 ["shift", "2", "3", "0", "1"],
 ["zero", "0"]]

def A : Vocabulary := [⟨"turn",.binary⟩,⟨"start",.nullary⟩]
def B : Vocabulary := [⟨"mix",.binary⟩,⟨"seed",.nullary⟩]
def C : Vocabulary := [⟨"diff",.binary⟩,⟨"shift",.unary⟩,⟨"zero",.nullary⟩]

def basic : Model 3 :=
  [("diff",[0,3,2,1,1,0,3,2,2,1,0,3,3,2,1,0]),("shift",[2,3,0,1]),("zero",[0])]
def changed : Model 3 :=
  [("diff",[2,1,0,3,3,2,1,0,0,3,2,1,1,0,3,2]),("shift",[2,3,0,1]),("zero",[0])]

def original : Program A :=
  .letE (.prim (.call ⟨"start",.nullary⟩ (by decide)) .unit)
    (.letE (.prim (.call ⟨"turn",.binary⟩ (by decide))
      (.pair (.var (.there (.there .here))) (.var (.there .here)))) (.var .here))

def first : MapOf A B :=
  extend ⟨"turn",.binary⟩
    (.prim (.call ⟨"mix",.binary⟩ (by decide)) (.pair (.snd (.var .here)) (.fst (.var .here))))
    (extend ⟨"start",.nullary⟩ (.prim (.call ⟨"seed",.nullary⟩ (by decide)) .unit) empty)

def diff : Op C (.prod .base .base) .base := .call ⟨"diff",.binary⟩ (by decide)
def shift : Op C .base .base := .call ⟨"shift",.unary⟩ (by decide)
def zero : Op C .unit .base := .call ⟨"zero",.nullary⟩ (by decide)

def second : MapOf B C :=
  extend ⟨"mix",.binary⟩
    (.letE (.prim diff (.pair (.fst (.var .here)) (.snd (.var .here)))) (.prim shift (.var .here)))
    (extend ⟨"seed",.nullary⟩ (.prim zero .unit) empty)

def job : Job :=
  ⟨A, B, C, "move", original, first, second, 3, [("changed",changed),("basic",basic)]⟩

theorem parsed : read tokens = .ok job := by rfl

theorem tokens_read : rows source = tokens := by decide +kernel

theorem linked : read (rows source) = .ok job :=
  (congrArg read tokens_read).trans parsed

def direct : Program C :=
  .letE (.prim zero .unit)
    (.letE (.prim diff (.pair (.var (.there .here)) (.var (.there (.there .here)))))
      (.prim shift (.var .here)))

theorem agrees (m : Model 3) (x v : Value 3) :
    run m job.translated x v = run m direct x v := by
  rw [run_eq, run_eq]
  rfl

def parity : View 3 := view [0,1,0,1]

theorem retarget : Preserves C parity basic changed :=
  Laws.preserves (by decide +kernel)

example (x v : Value 3) :
    parity (run basic job.translated x v) = parity (run changed job.translated x v) :=
  retarget _ _ _ _ _ rfl rfl

example : run basic job.translated 0 1 = 3 ∧ run changed job.translated 0 1 = 1 := by
  rw [agrees, agrees, run_eq, run_eq]
  exact ⟨rfl,rfl⟩

/-- A law the syntax of the images alone does not enforce. -/
def turn (m : Model 3) (x v : Value 3) : Value 3 :=
  Interpretation.pull first (Interpretation.pull second (meaning m))
    (.call ⟨"turn",.binary⟩ (by decide)) (x,v)

def start (m : Model 3) : Value 3 :=
  Interpretation.pull first (Interpretation.pull second (meaning m))
    (.call ⟨"start",.nullary⟩ (by decide)) ()

example : (∀ x v, turn basic (turn basic x v) v = x) ∧
    (∀ x v, turn changed (turn changed x v) v = x) := by decide +kernel

example : turn basic (start basic) (start basic) ≠ start basic ∧
    turn changed (start changed) (start changed) = start changed ∧
    parity (turn basic (start basic) (start basic)) = parity (start basic) := by
  decide +kernel

end TurnTrial
