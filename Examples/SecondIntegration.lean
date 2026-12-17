import Applications.Stack.DemandCompiler
import Applications.Intervals.Arithmetic

/-! Demand cleanup and interval certification with the same measured rational
execution. Only pointwise enclosure is needed from the interval compiler. -/
namespace Examples.SecondIntegration
open FirstOrderCompiler StackMachine FirstOrderCompiler.Support.Demand
open IntervalAnalysis

abbrev Scalar := Term Arithmetic.Prim [.base] .base

def answer (t : Scalar) (x : ℚ) : ℚ := eval Arithmetic.meaning t ((),x)
def box (t : Scalar) (i : Interval) : Interval :=
  (IntervalAnalysis.compile t).impl ((),i)

def measure (t : Scalar) (x : ℚ) (s : List Ty) (tail : Stack ℚ s) :=
  runMeasured (@Arithmetic.meaning ℚ _) (compileCode t s) (((),x),tail)

theorem measured (t : Scalar) (x : ℚ) (s : List Ty) (tail : Stack ℚ s) :
    measure t x s tail = ((answer t x,tail),(compileCode t s).instructions) :=
  compileCode_measured_correct_of _ _ (fun _ _ => rfl) _ _ _ _

theorem retained (t : Scalar) (x : ℚ) : answer (cleanup t).code x = answer t x :=
  (cleanup t).result (@Arithmetic.meaning ℚ _) x

theorem encloses (t : Scalar) {x : ℚ} {i : Interval} (h : Contains i x) :
    Contains (box t i) (answer t x) :=
  compile_contains t (box := ((),i)) (ρ := ((),x)) ⟨trivial,h⟩

/-- Analyze either side of cleanup. Both certificates apply to the same
physical result and the resource comparison uses the same two programs. -/
theorem together (t : Scalar) {x : ℚ} {i : Interval} (h : Contains i x)
    (s : List Ty) (tail : Stack ℚ s) :
    let u := (cleanup t).code
    let m := measure u x s tail
    m.1 = (measure t x s tail).1 ∧
    Contains (box t i) m.1.1 ∧ Contains (box u i) m.1.1 ∧
    m.2 ≤ (measure t x s tail).2 := by
  dsimp only
  rw [measured, measured]
  exact ⟨congrArg (fun a => (a,tail)) (retained t x),
    (retained t x).symm ▸ encloses t h, encloses _ h, cleanup_steps s t⟩

def cancel : Scalar := .prim .add (.pair (.var .here) (.prim .neg (.var .here)))
def zero : Scalar := .prim (.literal 0) .unit
def waste : Scalar :=
  .fst (.pair cancel (.prim .mul (.pair (.var .here) (.var .here))))

theorem narrower :
    (∀ x, answer cancel x = answer zero x) ∧ box cancel unitBox ≠ box zero unitBox := by
  constructor
  · intro x
    simp [answer, cancel, zero, eval, Arithmetic.meaning]
  · exact interval_cancellation_is_wider.2

theorem live {x : ℚ} (h : Contains unitBox x) (s : List Ty) (tail : Stack ℚ s) :
    Contains (box waste unitBox) (measure (cleanup waste).code x s tail).1.1 :=
  (together waste h s tail).2.1

theorem prices : (compileCode waste []).instructions = 29 ∧
    (compileCode (cleanup waste).code []).instructions = 11 := ⟨rfl,rfl⟩
end Examples.SecondIntegration
