import Examples.InterpretationReplay
import Examples.FiniteAssignment

/-! Independent client using the original compiler and finite reader. -/
namespace FivePoint
open SquareKit SquareKit.FiniteTheory SquareKit.FiniteTheory.Translation FirstOrderCompiler

def s : Symbol := ⟨"p0",.binary⟩
def t : Symbol := ⟨"p1",.binary⟩
def source : Program [s] :=
  .prim (.call s (by simp)) (.pair (.var (.there .here)) (.var .here))
def body : FiniteTheory.Expr [t] [s.arity.input] :=
  .prim (.call t (by simp)) (.pair (.snd (.var .here)) (.fst (.var .here)))
def flip : MapOf [s] [t] := extend s body empty
def assignment : Assignment [t] 4 := fun a => by
  obtain ⟨u,h⟩ := a
  obtain rfl := List.mem_singleton.mp h
  exact fun p => (p.1 : Value 4) - p.2
def table := Assignment.encode assignment
def translated := Interpretation.translate flip source
def result (x y : Value 4) := run table translated x y

theorem correct (x y : Value 4) : result x y = y - x := by
  rw [result,run_eq]
  exact congrFun (congrFun (Assignment.read_encode (by simp [UniqueNames]) assignment)
    ⟨t,by simp⟩) ((y,x) : Value 4 × Value 4)

end FivePoint
