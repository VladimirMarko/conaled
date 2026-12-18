import Applications.AD.Compiler
import Applications.AD.Secant
import Applications.Incremental.Arithmetic
import Applications.Incremental.MeasuredStack

/-! Select a scale when installing primitive handlers for unchanged stack code. -/
namespace Applications.AD.ScaledCompiler
open FirstOrderCompiler Incremental

inductive Mode (R : Type) where
  | tangent
  | exact
  | step (t : R)

variable {R : Type} [CommRing R]

def Mode.scale : Mode R → R
  | .tangent => 0
  | .exact => 1
  | .step t => t

def Mode.product (m : Mode R) (x y u v : R) : R :=
  let d := x * v + u * y
  match m with
  | .tangent => d
  | .exact => d + u * v
  | .step t => d + t * u * v

abbrev edits (m : Mode R) : ChangeObj := ⟨R, R, fun x u => x + m.scale * u⟩

def rules (m : Mode R) :
    Compiler.Primitives (edits m) Arithmetic.Prim (@Arithmetic.meaning R _) where
  change := fun {a b} p => match p with
    | .literal _ => fun _ _ => 0
    | .add => fun _ dp => dp.1 + dp.2
    | .mul => fun p dp => m.product p.1 p.2 dp.1 dp.2
    | .neg => fun _ dx => -dx
  correct p x dx := by
    cases p <;> cases m <;>
      dsimp [Arithmetic.meaning, Compiler.update, edits, Mode.scale, Mode.product] <;> ring

theorem exact_handler :
    @MeasuredStack.execute _ _ _ (rules (.exact : Mode R)) =
      @MeasuredStack.execute _ _ _ (arithmeticPrimitives R) := by
  funext a b p x
  cases p <;> rfl

noncomputable section

def pack : (a : Ty) → (Val ℝ a × Val ℝ a) ≃ Val (ℝ × ℝ) a
  | .base => Equiv.refl _
  | .unit => Equiv.prodPUnit Unit
  | .prod a b => (Equiv.prodProdProdComm _ _ _ _).trans
      ((pack a).prodCongr (pack b))

def observe {a b : Ty} (s : ℝ) (f : DMap (Val ℝ a) (Val ℝ b))
    (x : Val (ℝ × ℝ) a) : Val (ℝ × ℝ) b :=
  pack b ((square (f.secant s)).impl ((pack a).symm x))

variable {Prim : Ty → Ty → Type}

def sound (P : FirstOrder.PrimitiveD Prim) (s : ℝ) :
    Sound (ℝ × ℝ) (FirstOrder.target P) (fun p => observe s (P p)) where
  denote f := observe s f
  ident {a} x := by
    have h (v u : Val ℝ a) : ((DMap.ident).secant s).change v u = u := by
      by_cases hs : s = 0 <;> simp [DMap.secant, DMap.ident, hs]
    unfold observe
    simp only [FirstOrder.target, square, h]
    exact (pack a).apply_symm_apply x
  comp {a b c} g f x := by
    unfold observe
    erw [DMap.secant_comp, (pack b).symm_apply_apply]
    rfl
  terminal _ := rfl
  fst {a b} x := by
    unfold observe
    simp only [FirstOrder.target, square, DMap.fst, DMap.secant_linear]
    exact (pack a).apply_symm_apply x.1
  snd {a b} x := by
    unfold observe
    simp only [FirstOrder.target, square, DMap.snd, DMap.secant_linear]
    exact (pack b).apply_symm_apply x.2
  pair f g x := by
    unfold observe
    erw [DMap.secant_pair]
    rfl
  primitive _ _ := rfl

/-- One local obligation per primitive. The same bytecode and arbitrary tail
work at every scale, including a non-injective update at zero. -/
theorem stack_secant (P : FirstOrder.PrimitiveD Prim) (s : ℝ)
    (exec : {a b : Ty} → Prim a b → Val (ℝ × ℝ) a → Val (ℝ × ℝ) b)
    (localRule : ∀ {a b} (p : Prim a b) x, exec p x = observe s (P p) x)
    (t : Term Prim Γ a) (tail : List Ty) (x u : Val ℝ (context Γ))
    (z : StackMachine.Stack (ℝ × ℝ) tail) :
    StackMachine.runMeasured exec (StackMachine.compileCode t tail)
        (pack (context Γ) (x,u), z) =
      ((pack a ((FirstOrder.compile P t).primal x,
        ((FirstOrder.compile P t).secant s).change x u), z),
        (StackMachine.compileCode t tail).instructions) := by
  have h := SquareKit.FirstOrderNaturality.compile_sound _ (sound P s) t
    (pack (context Γ) (x,u))
  rw [StackMachine.compileCode_measured_correct_of (fun p => observe s (P p)) exec @localRule, ← h]
  dsimp only [sound, observe]
  rw [(pack (context Γ)).symm_apply_apply]
  rfl

end
end Applications.AD.ScaledCompiler
