import Applications.AD.PassOrigins
import Applications.AD.ScaledCompiler
import Examples.ScopedSensitivity

/-! Label before copying. Forget labels only at the interface requesting shared inputs. -/
namespace Examples.PassOrigins
open Applications.AD.Scalar Applications.AD.Scalar.Origin Applications.Containers.OpenTerm
open SquareKit.DependentTheoryMaps

def product : Term Bool := mul (.var false) (.var true)
def twice : Term (Fin 1 ⊕ Bool) := add (.var (.inl 0)) (.var (.inl 0))
def source := letE product twice
def target := twice.subst (inlineArg product)

example : ports source = [false,true] ∧ ports target = [false,true,false,true] :=
  ⟨rfl,rfl⟩

theorem roundtrip : Preserves id source source :=
  Origin.compose (a := id) (b := id) (u := target) (Origin.inline product twice) (share product twice)

example (x : Bool → ℝ) (i : Bool) (j : Addr product) :
    through source (fun _ => product) x i j = through target (fun _ => product) x i j :=
  copies (Origin.inline product twice) _ _ _ _

example : Preserves id (source.subst (fun _ => target)) (target.subst (fun _ => source)) :=
  nested (Origin.inline product twice) (fun _ => share product twice)

def captured : Term (Fin 1 ⊕ Bool) :=
  letE (.var (.inr false)) (add (.var (.inr (.inl 0))) (.var (.inl 0)))

example : ports (captured.subst (inlineArg product)) = [false,false,true] := rfl

example (x : Bool → ℝ) :
    group (letE product captured) x true = group (captured.subst (inlineArg product)) x true :=
  transport (Origin.inline product captured) x true

def ignored : Term (Fin 1 ⊕ Bool) := .var (.inr true)

example (x : Bool → ℝ) : group (letE product ignored) x false = 0 := by
  rw [transport (Origin.inline product ignored), group]
  have h : Finset.univ.filter (fun p => (ports (ignored.subst (inlineArg product))).get p = false)
      = ∅ := by decide
  rw [h, Finset.sum_empty]

def lhs : Term (Fin 3) := add (mul (.var 0) (.var 1)) (.var 2)
def rhs : Term (Fin 3) := add (.var 0) (mul (.var 1) (.var 2))

theorem rejected (x : Fin 3 → ℝ) (h : x 1 = -1) :
    group lhs x 0 ≠ group rhs x 0 := by
  unfold group
  rw [← fiber, ← fiber]
  let u : Fin 3 → ℝ := Pi.single 0 1
  change x 0 * u 1 + x 1 * u 0 + u 2 ≠ u 0 + (x 1 * u 2 + x 2 * u 1)
  norm_num [u,h,Pi.single_apply]

example : ¬ Preserves id lhs rhs := by
  intro h
  exact rejected (fun _ => -1) rfl (transport h _ _)

example (x : Bool → ℝ) (h : x true = -1) :
    group ScopedSensitivity.left x false = 0 ∧ group ScopedSensitivity.right x false = 0 := by
  unfold group
  rw [← fiber, ← fiber, ← ScopedSensitivity.agree]
  let u : Bool → ℝ := Pi.single false 1
  suffices x false * u true + x true * u false + u false = 0 from ⟨this,this⟩
  simp [u,h]

example : Preserves (fun i : Fin 3 => (2 : Fin 3) - i) lhs rhs := by
  unfold Preserves
  rw [← compile_rename]
  apply Applications.AD.DMap.ext
  intro x
  rw [correct,correct,rename]
  change x 2 * x 1 + x 0 = x 0 + x 1 * x 2
  ring

section
open Applications.AD.ScaledCompiler Incremental StackMachine
abbrev Binary := FirstOrderCompiler.Term Arithmetic.Prim [.prod .base .base] .base
def times : Binary := .prim .mul (.pair Arithmetic.x Arithmetic.y)
def retained : Binary := .letE times (.prim .add (.pair (.var .here) (.var .here)))
def copied : Binary := .prim .add (.pair times times)

def query (t : Binary) (x y : ℤ) (i : Bool) :=
  runMeasured (MeasuredStack.execute (rules (.tangent : Mode ℤ))) (compileCode t [])
    (((),(x,if i then 0 else 1),(y,if i then 1 else 0)),())


example (x : Bool → ℝ) :
    FirstOrderCompiler.eval Arithmetic.meaning retained ((),(x false,x true)) =
      eval realOps source x ∧
    FirstOrderCompiler.eval Arithmetic.meaning copied ((),(x false,x true)) =
      eval realOps target x := ⟨rfl,rfl⟩

/-- Both programs encode the two labels directly as input projections. -/
theorem results (x y : ℤ) (i : Bool) :
    let result := ((x*y+x*y, if i then x+x else y+y),())
    query retained x y i = (result,29) ∧ query copied x y i = (result,32) := by
  let u : ℤ := if i then 0 else 1
  let v : ℤ := if i then 1 else 0
  have h : x*v+u*y + (x*v+u*y) = if i then x+x else y+y := by
    cases i <;> simp [u,v]
  unfold query
  rw [compileCode_measured_correct_of _ _ (fun _ _ => rfl),
    compileCode_measured_correct_of _ _ (fun _ _ => rfl)]
  simp only [← h]
  exact ⟨rfl,rfl⟩

example : query retained 3 3 false = (((18,6),()),29) ∧
    query copied 3 3 false = (((18,6),()),32) := by decide

theorem attribution (x : Bool → ℝ) (i : Bool) :
    group target x i = if i then x false + x false else x true + x true := by
  rw [target, ← transport (Origin.inline product twice),group,← fiber]
  let u : Bool → ℝ := Pi.single i 1
  change x false * u true + x true * u false + (x false * u true + x true * u false) = _
  cases i <;> simp [u]

end
end Examples.PassOrigins
