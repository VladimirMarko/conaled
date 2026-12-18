import Applications.AD.ScaledCompiler
import Examples.ArithmeticPipeline
import Examples.ScaledChange
import Mathlib.Analysis.Calculus.Deriv.Abs

/-! Endpoint and interior specializations on the shared arithmetic vocabulary. -/
namespace Examples.ScaledCompiler
open Applications.AD Applications.AD.ScaledCompiler Examples.ArithmeticPipeline
open FirstOrderCompiler Incremental

theorem installed (m : Mode ℝ) {a b : Ty} (p : Arithmetic.Prim a b)
    (x : Val (ℝ × ℝ) a) :
    MeasuredStack.execute (rules m) p x = observe m.scale (realADPrimitives p) x := by
  cases p with
  | literal n =>
    change ((n : ℝ), (0 : ℝ)) = ((n : ℝ), ((DMap.constant (n : ℝ) : DMap Unit ℝ).secant m.scale).change () ())
    simp [DMap.secant, DMap.constant]
  | neg =>
    change (-x.1,-x.2) = (-x.1, ((DMap.neg DMap.ident : DMap ℝ ℝ).secant m.scale).change x.1 x.2)
    by_cases h : m.scale = 0 <;> simp [DMap.secant, DMap.neg, DMap.ident, h]
  | add =>
    change (x.1.1 + x.2.1, x.1.2 + x.2.2) =
      (x.1.1 + x.2.1, ((DMap.add DMap.fst DMap.snd : DMap (ℝ × ℝ) ℝ).secant m.scale).change
        (x.1.1,x.2.1) (x.1.2,x.2.2))
    rw [DMap.secant_add, DMap.fst, DMap.snd, DMap.secant_linear, DMap.secant_linear]
    rfl
  | mul =>
    change (x.1.1 * x.2.1, m.product x.1.1 x.2.1 x.1.2 x.2.2) =
      (x.1.1 * x.2.1, ((DMap.mul DMap.fst DMap.snd : DMap (ℝ × ℝ) ℝ).secant m.scale).change
        (x.1.1,x.2.1) (x.1.2,x.2.2))
    rw [DMap.secant_mul, DMap.fst, DMap.snd, DMap.secant_linear, DMap.secant_linear]
    refine Prod.ext rfl ?_
    change m.product x.1.1 x.2.1 x.1.2 x.2.2 = x.1.1 * x.2.2 + x.2.1 * x.1.2 + m.scale * x.1.2 * x.2.2
    cases m <;> dsimp [Mode.product, Mode.scale] <;> ring

theorem at_zero (t : Term Arithmetic.Prim Γ a) (tail : List Ty)
    (x u : Val ℝ (context Γ)) (z : StackMachine.Stack (ℝ × ℝ) tail) :
    StackMachine.runMeasured (MeasuredStack.execute (rules (.tangent : Mode ℝ)))
        (StackMachine.compileCode t tail) (pack (context Γ) (x,u), z) =
      ((pack a (eval Arithmetic.meaning t x, fderiv ℝ (eval Arithmetic.meaning t) x u), z),
        (StackMachine.compileCode t tail).instructions) := by
  rw [stack_secant realADPrimitives (Mode.tangent (R := ℝ)).scale _ (installed .tangent),
    ← compile_real_forward]
  simp only [Mode.scale, DMap.secant, ite_true]
  rfl

def trial (m : Mode ℤ) (x y u v : ℤ) :=
  StackMachine.runMeasured (MeasuredStack.execute (rules m))
    (StackMachine.compileCode Arithmetic.shared []) (((), (x,u), (y,v)), ())

theorem simultaneous :
    trial .tangent 2 3 1 (-1) = (((38,13),()),40) ∧
    trial .exact 2 3 1 (-1) = (((38,1),()),40) ∧
    trial (.step 2) 2 3 1 (-1) = (((38,-9),()),40) := by decide

/-- Same old result and same first change. A later edit distinguishes the inputs. -/
example :
    trial .exact 2 3 (-2) 0 = trial .exact 2 (-3) (-2) 0 ∧
    trial .exact 0 3 1 1 ≠ trial .exact 0 (-3) 1 1 := by decide

example :
    trial .exact 3 2 (-1) 1 = (((39,-1),()),40) ∧
    trial .tangent 1 1 2 (-3) = (((2,0),()),40) := by decide

def handlers : StackMachine.Program Arithmetic.Prim a s b t → List String
  | .nil => []
  | .cons (.primitive p) q => Arithmetic.name p :: handlers q
  | .cons _ q => handlers q

example : handlers (StackMachine.compileCode Arithmetic.shared []) = ["MUL","MUL","ADD"] :=
  by decide

open Examples.ScaledChange in
example : ¬ ∀ x u v : ℝ, ((first 2).secant 2).change (x,u) (0,v) =
    (sq.secant 2).change (x + 2*u) v := by
  rw [vertical_iff]
  norm_num

/-- The analytic primitive obligation fails before any bytecode is run. -/
example : ¬ ∃ L : ℝ →L[ℝ] ℝ, HasFDerivAt (abs : ℝ → ℝ) L 0 := by
  rintro ⟨_, h⟩
  exact not_differentiableAt_abs_zero h.differentiableAt

example (t : Term Arithmetic.Prim Γ a) (s : List Ty)
    (x : StackMachine.Stack (ℤ × ℤ) (context Γ :: s)) :
    StackMachine.runMeasured (MeasuredStack.execute (rules (.exact : Mode ℤ)))
        (StackMachine.compileCode t s) x =
      StackMachine.runMeasured (MeasuredStack.execute (arithmeticPrimitives ℤ))
        (StackMachine.compileCode t s) x := by
  rw [exact_handler]

end Examples.ScaledCompiler
