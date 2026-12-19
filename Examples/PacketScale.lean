import Applications.Progress.FoldTransport
import Applications.AD.Rectangle
import Examples.ScaledCompiler
import Examples.PacketResume

/-! Compare the installed parser and a cubic update under arbitrary physical cuts. -/
namespace PacketScale
open Applications.AD.ScaledCompiler Examples.ScaledCompiler
open FirstOrderCompiler Incremental DeferredFold

def cubic : Term Arithmetic.Prim [.base] .base :=
  .letE (.prim .mul (.pair (.var .here) (.var .here)))
    (.prim .mul (.pair (.var .here) (.var (.there .here))))

variable {R : Type} [CommRing R]

def runCube (m : Mode R) (x u : R) :=
  StackMachine.runMeasured (MeasuredStack.execute (rules m))
    (StackMachine.compileCode cubic []) (((),(x,u)),())

def output (m : Mode R) (x u : R) := (runCube m x u).1.1

theorem update (m : Mode R) (x u : R) :
    (output m x u).1 + m.scale * (output m x u).2 =
      (x + m.scale*u)*(x + m.scale*u)*(x + m.scale*u) :=
  MeasuredStack.run_update (rules m) cubic [] ((),x) ((),u) ()

theorem pair (m : Mode R) (x u : R) : output m x u =
    (x*x*x,m.product (x*x) x (m.product x x u u) u) := rfl

def edit (m : Mode R) (x u : R) := x + m.scale*u

def initializeAt (x : R) := (x,x*x*x)

def applyEdit (m : Mode R) (s : R × R) (u : R) :=
  (edit m s.1 u, s.2 + m.scale * (output m s.1 u).2)

theorem one (m : Mode R) (x u : R) :
    initializeAt (edit m x u) = applyEdit m (initializeAt x) u :=
  Prod.ext rfl (update m x u).symm

theorem history (m : Mode R) (t : Machine R R) (ns : List Nat) :
    Sum.map initializeAt (project initializeAt) (resume (edit m) t ns) =
      resume (applyEdit m) (project initializeAt t) ns :=
  transport _ _ _ (one m) _ _

theorem packet (t : Machine Bool PacketParser.Word) (ns : List Nat) :
    Sum.map CommandChange.phase (project CommandChange.phase)
        (resume (fun w x => w ++ [x]) t ns) =
      resume PacketResume.update (project CommandChange.phase t) ns :=
  transport _ _ _ (fun w x => (PacketResume.letter w x).symm) _ _

theorem collision :
    ¬ ∃ next : ZMod 7 → ZMod 7 → ZMod 7, ∀ x u,
      next (initializeAt x).2 u = (applyEdit .exact (initializeAt x) u).2 := by
  rintro ⟨next,h⟩
  have a := h 1 1
  have b := h 2 1
  rw [show (initializeAt (2 : ZMod 7)).2 = (initializeAt 1).2 by decide] at b
  exact (by decide : (applyEdit .exact (initializeAt (1 : ZMod 7)) 1).2 ≠
    (applyEdit .exact (initializeAt (2 : ZMod 7)) 1).2) (a.symm.trans b)

theorem measured :
    runCube .tangent (2 : Int) 1 = (((8,12),()),28) ∧
    runCube .exact (2 : Int) 1 = (((8,19),()),28) ∧
    runCube (.step 2) (2 : Int) 1 = (((8,28),()),28) := by decide

theorem tangent (x u : ℝ) :
    (output .tangent x u).2 = fderiv ℝ (eval Arithmetic.meaning cubic) ((),x) ((),u) :=
  congrArg (fun z => z.1.1.2) (at_zero cubic [] ((),x) ((),u) ())

theorem vacuous (x u d : ℝ) :
    x*x*x + Mode.tangent.scale*d = (edit .tangent x u)*(edit .tangent x u)*(edit .tangent x u) := by
  simp [edit,Mode.scale]

theorem rejected : (output .tangent (2 : ℝ) 1).2 ≠ 0 := by
  rw [pair]
  norm_num [Mode.product]

theorem exact_run (x u : R) :
    runCube .exact x u = StackMachine.runMeasured (MeasuredStack.execute (arithmeticPrimitives R))
      (StackMachine.compileCode cubic []) (((),(x,u)),()) := by
  rw [runCube,exact_handler]

open Applications.AD.Rectangle
open scoped ContDiff

theorem smooth : ContDiff ℝ ∞ (fun x : ℝ => x*x*x) :=
  (contDiff_id.mul contDiff_id).mul contDiff_id

theorem vertical_failure :
    mixed smooth 2 2 0 0 0 1 = 16 ∧
    (output (.step 2) (0 : ℝ) 1).2 = 4 := by
  rw [corners _ (by norm_num) (by norm_num),pair]
  norm_num [Mode.product,smul_eq_mul]

theorem scale (s x u : R) :
    (output (.step s) x u).2 = 3*x*x*u + 3*s*x*u*u + s*s*u*u*u := by
  rw [pair]
  simp only [Mode.product]
  ring

theorem formula (x u : ℝ) : step smooth 0 (x,u) = 3*x*x*u := by
  have id := hasFDerivAt_id (𝕜 := ℝ) x
  rw [Applications.AD.Rectangle.zero]
  erw [((id.mul id).mul id).fderiv]
  simp
  ring

theorem interpreted (s x u : ℝ) :
    (output (.step s) x u).2 = step smooth s (x,u) := by
  rw [scale]
  by_cases h : s = 0
  · rw [h,formula]
    ring
  rw [nonzero smooth h]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem repeated (x u v w : ℝ) :
    mixed smooth 0 0 x u v w = 3*x^2*w + 6*x*v*u := by
  have he : step smooth 0 = fun p => 3*p.1*p.1*p.2 := funext fun p => formula _ _
  have a := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (x,u))
  have b := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (x,u))
  rw [mixed,Applications.AD.Rectangle.zero,he]
  erw [(((a.const_mul 3).mul a).mul b).fderiv]
  simp
  ring

def Test (x y d : R) :=
  (initializeAt (edit .exact x d)).2 = (initializeAt (edit .exact y d)).2

def SameFuture (x y : R) := ∀ d, Test x y d

/-- Two edits determined by the reference input suffice even over
rings with zero divisors. No division by three is required. -/
theorem two (x y : R) (a : Test x y (-y)) (b : Test x y (1-y)) :
    (x-y)^3 = 0 ∧ 3*(x-y) = 0 := by
  simp only [Test,initializeAt,edit,Mode.scale,one_mul] at a b
  constructor
  · linear_combination a
  · linear_combination (1-x+y)*b + (2+x-y)*a

theorem periods (x y : R) : SameFuture x y ↔ (x-y)^3 = 0 ∧ 3*(x-y) = 0 := by
  constructor
  · exact fun h => two x y (h _) (h _)
  · rintro ⟨a,b⟩ d
    simp only [Test,initializeAt,edit,Mode.scale,one_mul]
    linear_combination a + (y+d)*(x+d)*b

theorem separates [NoZeroDivisors R] (x y : R) : SameFuture x y ↔ x = y := by
  rw [periods]
  constructor
  · exact fun h => sub_eq_zero.mp (by simpa using h.1)
  · rintro rfl
    simp

def key : ZMod 9 →+* ZMod 3 := ZMod.castHom (by decide) (ZMod 3)

def decodeKey (k : ZMod 3) : ZMod 9 := (k.val : ZMod 9)^3

theorem read_key (x : ZMod 9) : decodeKey (key x) = (initializeAt x).2 := by
  revert x
  decide +kernel

theorem future_key (x y : ZMod 9) : SameFuture x y ↔ key x = key y := by
  rw [periods]
  revert x y
  decide +kernel

def compressed (x : ZMod 3) (d : ZMod 9) := x + key d

theorem three_states (t : Machine (ZMod 9) (ZMod 9)) (ns : List Nat) :
    Sum.map key (project key) (resume (edit .exact) t ns) =
      resume compressed (project key t) ns :=
  transport _ _ _ (fun x d => by simp [edit,Mode.scale,compressed]) _ _

example : SameFuture (0 : ZMod 9) 3 ∧ (0 : ZMod 9) ≠ 3 := by
  rw [future_key]
  decide

/-- At any physical cut, read out the same delivered cube or project
the remaining work to the same three-state machine. -/
theorem pasted (t : Machine (ZMod 9) (ZMod 9)) (ns : List Nat) :
    Sum.map Prod.snd (project (key ∘ Prod.fst))
        (resume (applyEdit .exact) (project initializeAt t) ns) =
      Sum.map decodeKey id (resume compressed (project key t) ns) := by
  rw [← history,← three_states]
  cases resume (edit Mode.exact) t ns with
  | inl x => exact congrArg Sum.inl (read_key x).symm
  | inr z => cases z <;> rfl

theorem key_onto : Function.Surjective key := by
  intro i
  exact ⟨(i.val : ZMod 9),by revert i; decide +kernel⟩

example :
    resume compressed (project key (.ready [2,4] 8)) [1,0,2] =
      .inr (.loaded 4 [] 1) ∧
    resume compressed (project key (.ready [2,4] 8)) [1,0,2,2] =
      .inl 2 := by decide

end PacketScale
