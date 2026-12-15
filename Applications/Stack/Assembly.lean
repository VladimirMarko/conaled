import SquareKit.FirstOrderProjection
import Applications.Stack.MeasuredRealization
import Applications.Stack.PrimitiveCalls

/-! Generate the existing typed stack sequence by composing functions on
suffixes. The builder never calls Program.append. -/
namespace StackMachine.Assembly
open FirstOrderCompiler SquareKit
variable {P : Ty → Ty → Type} {a b c : Ty}

abbrev Builder (P : Ty → Ty → Type) (a b : Ty) :=
  {s : List Ty} → {c : Ty} → {u : List Ty} → Program P b s c u → Program P a s c u

/-- Prepend each operation to its continuation. The right argument of
a pair still runs first, with the original input saved for the left one. -/
def build (P : Ty → Ty → Type) : Target P where
  Hom := Builder P
  ident p := p
  comp g f := fun {_ _ _} p => f (g p)
  terminal p := .cons .terminal p
  fst p := .cons .fst p
  snd p := .cons .snd p
  primitive op := fun {_ _ _} p => .cons (.primitive op) p
  pair f g := fun {_ _ _} p => .cons .dup (.cons .swap (.cons .push (g (.cons .pop
    (.cons .swap (.cons .push (f (.cons .pop p))))))))

/-- Reference interpretation used only to prove agreement. -/
def toBuilder (f : Certified P unitMeaning a b) : Builder P a b :=
  fun {s _ _} p => (f.code s).append p

def suffix (P : Ty → Ty → Type) :=
  FirstOrderNaturality.onArrows (target P unitMeaning) (build P) toBuilder

theorem laws : MapLaws (suffix P) (equality _) (equality _) where
  congr := by intros; subst_vars; rfl
  ident := rfl
  comp g f := by
    funext s c u p
    exact Program.append_assoc (f.code s) (g.code s) p

open FirstOrderNaturality in
theorem preserves : Preserves (suffix P) (equality _) (ofTarget (target P unitMeaning))
    (ofTarget (build P)) where
  terminal := rfl
  fst := rfl
  snd := rfl
  primitive _ := rfl
  pair f g := by
    funext s c u p
    change ((Certified.pair f g).code s).append p = _
    simp only [Certified.pair,Certified.comp,Certified.second,Certified.dup,Certified.swap,
      Certified.first,Program.append_assoc,Program.append]
    erw [Program.append_assoc]
    simp only [Program.append]
    erw [Program.append_assoc]
    rfl

/-- The suffix may consume saved slots and change the final stack shape. -/
theorem emit_eq (t : Term P Γ a) (p : Program P a s b u) :
    compile (build P) t p = (compileCode t s).append p := by
  have h := FirstOrderNaturality.map_compile (target P unitMeaning) (build P) toBuilder laws preserves t
  exact congrArg (fun f : Builder P (context Γ) a => f p) h.symm

def emit (t : Term P Γ a) (s : List Ty) : Program P (context Γ) s a s :=
  compile (build P) t .nil

theorem emit_code (t : Term P Γ a) (s : List Ty) :
    emit t s = compileCode t s :=
  (emit_eq t .nil).trans (Program.append_nil _)

theorem calls (t : Term P Γ a) (s : List Ty) :
    Traversal.calls (emit t s) = Resources.FoldCompiler.bodyCost (fun _ => 1) t := by
  rw [emit_code]
  exact Traversal.calls_compile unitMeaning t s

theorem measured {B : Type} (op execute : {a b : Ty} → P a b → Val B a → Val B b)
    (h : ∀ {a b} (p : P a b) x, execute p x = op p x)
    (t : Term P Γ a) (s : List Ty) (ρ : Val B (context Γ)) (z : Stack B s) :
    runMeasured execute (emit t s) (ρ,z) = ((eval op t ρ,z),(emit t s).instructions) := by
  rw [emit_code]
  exact compileCode_measured_correct_of op execute h t s ρ z

/-- Reuse the ordinary semantic certificate. Only the code builder is replaced. -/
@[macro_inline] def realize {B : Type} (op : {a b : Ty} → P a b → Val B a → Val B b)
    (t : Term P Γ a) : CodeRealization op (context Γ) a where
  model := (compileRealization op t).model
  value := emit t
  correct := (funext (emit_code t)).trans (compileRealization op t).correct

theorem realize_eq {B : Type} (op : {a b : Ty} → P a b → Val B a → Val B b)
    (t : Term P Γ a) : realize op t = compileRealization op t :=
  CodeRealization.eq_of_value_eq (funext (emit_code t))

end StackMachine.Assembly
