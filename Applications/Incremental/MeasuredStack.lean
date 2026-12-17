import Applications.Incremental.Core
import Applications.Stack.MeasuredRealization

/-! Run selected stack code with a finite change at each scalar.
A primitive instruction computes the old result and its change together.
The unit tariff counts that instruction once and excludes packing and unpacking. -/
namespace Incremental.MeasuredStack
open FirstOrderCompiler

/-- Move changes from a separate product tree into the corresponding scalar slots. -/
def layout (A : ChangeObj) : (a : Ty) →
    (Val A.X a × Compiler.Delta A a) ≃ Val (A.X × A.Delta) a
  | .base => Equiv.refl _
  | .unit => Equiv.prodPUnit Unit
  | .prod a b => (Equiv.prodProdProdComm _ _ _ _).trans
      ((layout A a).prodCongr (layout A b))

variable {A : ChangeObj} {Prim : Ty → Ty → Type}
  {meaning : {a b : Ty} → Prim a b → Val A.X a → Val A.X b}
  (P : Compiler.Primitives A Prim meaning)

private def interpret {a b : Ty} (f : Map (Compiler.object A a) (Compiler.object A b))
    (x : Val (A.X × A.Delta) a) : Val (A.X × A.Delta) b :=
  layout A b ((square f).impl ((layout A a).symm x))

/-- A local installation of the supplied finite-change rules. -/
def execute {a b : Ty} (p : Prim a b) : Val (A.X × A.Delta) a → Val (A.X × A.Delta) b :=
  interpret (A := A) (a := a) (b := b) ((Compiler.target A P).primitive p)

private def sound : Sound (A.X × A.Delta) (Compiler.target A P) (execute P) where
  denote {a b} := interpret (A := A) (a := a) (b := b)
  ident x := (layout A _).apply_symm_apply x
  comp {a b c} g f x := by
    unfold interpret
    erw [(layout A b).symm_apply_apply]
    rfl
  terminal _ := rfl
  fst {a b} x := (layout A a).apply_symm_apply x.1
  snd {a b} x := (layout A b).apply_symm_apply x.2
  pair _ _ _ := rfl
  primitive _ _ := rfl

variable (t : Term Prim Γ a) (s : List Ty) (x : Val A.X (context Γ))
  (dx : Compiler.Delta A (context Γ)) (z : StackMachine.Stack (A.X × A.Delta) s)

/-- Select bytecode before choosing the primitive interpretation. -/
def run :=
  let result := StackMachine.runMeasured (execute P) (StackMachine.compileCode t s)
    (layout A (context Γ) (x, dx), z)
  (((layout A a).symm result.1.1, result.1.2), result.2)

/-- Executing the selected code computes the entire incremental witness,
including the particular change chosen by the incremental compiler. -/
theorem run_eq :
    run P t s x dx z =
      (((Compiler.compileSquare A P t).impl (x, dx), z),
        (StackMachine.compileCode t s).instructions) := by
  have h := SquareKit.FirstOrderNaturality.compile_sound _ (sound P) t
    (layout A (context Γ) (x, dx))
  unfold run
  rw [StackMachine.compileCode_measured_correct_of (execute P) (execute P) (by intros; rfl), ← h]
  have old := SquareKit.FirstOrderNaturality.compile_sound _ (Compiler.sound A P) t x
  change (compile (Compiler.target A P) t).run x = eval meaning t x at old
  dsimp only [sound, interpret]
  erw [(layout A a).symm_apply_apply, (layout A (context Γ)).symm_apply_apply]
  dsimp only [square, Compiler.compileSquare]
  erw [old]
  rfl

/-- Update the measured result to recover ordinary evaluation at the edited input. -/
theorem run_update :
    let out := (run P t s x dx z).1.1
    Compiler.update A a out.1 out.2 = eval meaning t (Compiler.update A (context Γ) x dx) := by
  rw [run_eq]
  exact (Compiler.compileSquare A P t).commutes (x, dx)

end Incremental.MeasuredStack
