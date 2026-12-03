import Applications.Stack.Machine
import SquareKit.ExecutableRealization

/-! Executable typed code selected from the existing certified stack compiler.
The code-construction path needs no primitive interpreter. Execution has a
separate, explicit primitive interpretation argument. -/
namespace StackMachine
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FirstOrderCompiler
open SquareKit.ExecutableRealization

/-- Every first-order type has a canonical value over the singleton base. -/
def unitValue : (a : Ty) → Val Unit a
  | .base => ()
  | .unit => ()
  | .prod a b => (unitValue a, unitValue b)

/-- A computational interpretation used only to obtain the existing code recipe. -/
def unitMeaning {Prim : Ty → Ty → Type} {a b : Ty} (_ : Prim a b) :
    Val Unit a → Val Unit b := fun _ => unitValue b

/-- This uses the original target and source compiler, without a semantic input. -/
def compileCode {Prim : Ty → Ty → Type} (t : Term Prim Γ a) :
    ∀ s, Program Prim (context Γ) s a s :=
  (compile (target Prim unitMeaning) t).code

private theorem compileVar_code_independent {B C : Type} {Prim : Ty → Ty → Type}
    (m : {a b : Ty} → Prim a b → Val B a → Val B b)
    (n : {a b : Ty} → Prim a b → Val C a → Val C b)
    (v : Var Γ a) :
    (compileVar (target Prim m) v).code = (compileVar (target Prim n) v).code := by
  induction v with
  | here => rfl
  | there v ih =>
    funext s
    exact congrArg (fun f => (Certified.fst (meaning := m) _ _).code s |>.append (f s)) ih

private theorem comp_code_congr {B C : Type} {Prim : Ty → Ty → Type}
    {m : {a b : Ty} → Prim a b → Val B a → Val B b}
    {n : {a b : Ty} → Prim a b → Val C a → Val C b}
    {f : Certified Prim m a b} {f' : Certified Prim n a b}
    {g : Certified Prim m b c} {g' : Certified Prim n b c}
    (hf : f.code = f'.code) (hg : g.code = g'.code) :
    (Certified.comp g f).code = (Certified.comp g' f').code := by
  change (fun s => (f.code s).append (g.code s)) = _
  rw [hf, hg]
  rfl

private theorem pair_code_congr {B C : Type} {Prim : Ty → Ty → Type}
    {m : {a b : Ty} → Prim a b → Val B a → Val B b}
    {n : {a b : Ty} → Prim a b → Val C a → Val C b}
    {f : Certified Prim m a b} {f' : Certified Prim n a b}
    {g : Certified Prim m a c} {g' : Certified Prim n a c}
    (hf : f.code = f'.code) (hg : g.code = g'.code) :
    (Certified.pair f g).code = (Certified.pair f' g').code := by
  cases f; cases f'; cases g; cases g'
  cases hf; cases hg
  rfl

/-- Primitive meanings and their base carrier do not affect the selected code. -/
theorem compile_code_independent {B C : Type} {Prim : Ty → Ty → Type}
    (m : {a b : Ty} → Prim a b → Val B a → Val B b)
    (n : {a b : Ty} → Prim a b → Val C a → Val C b)
    (t : Term Prim Γ a) :
    (compile (target Prim m) t).code = (compile (target Prim n) t).code := by
  induction t with
  | var v => exact compileVar_code_independent m n v
  | unit => rfl
  | pair t u it iu => exact pair_code_congr it iu
  | fst t it => exact comp_code_congr it rfl
  | snd t it => exact comp_code_congr it rfl
  | letE t u it iu => exact comp_code_congr (pair_code_congr rfl it) iu
  | prim p t it => exact comp_code_congr it rfl

/-- The old arbitrary-tail guarantee, for the interpreter chosen at execution. -/
theorem compileCode_correct {B : Type} {Prim : Ty → Ty → Type}
    (meaning : {a b : Ty} → Prim a b → Val B a → Val B b)
    (t : Term Prim Γ a) (s : List Ty) (ρ : Val B (context Γ)) (z : Stack B s) :
    run meaning (compileCode t s) (ρ, z) = (eval meaning t ρ, z) := by
  rw [compileCode, ← compile_code_independent meaning unitMeaning t]
  exact compile_correct meaning t s ρ z

/-- The complete original certificate is retained logically, not reconstructed
from code alone. The selected observation is the typed code for every tail. -/
abbrev CodeRealization {B : Type} {Prim : Ty → Ty → Type}
    (meaning : {a b : Ty} → Prim a b → Val B a → Val B b) (a b : Ty) :=
  Realization (@Certified.code B Prim meaning a b)

/-- Stage the semantic argument into the erased constructor position. -/
@[macro_inline] def compileRealization {B : Type} {Prim : Ty → Ty → Type}
    (meaning : {a b : Ty} → Prim a b → Val B a → Val B b)
    (t : Term Prim Γ a) : CodeRealization meaning (context Γ) a where
  model := Erased.mk (compile (target Prim meaning) t)
  value := compileCode t
  correct := by simpa [compileCode] using compile_code_independent unitMeaning meaning t

@[simp] theorem recover_compileRealization {B : Type} {Prim : Ty → Ty → Type}
    (meaning : {a b : Ty} → Prim a b → Val B a → Val B b) (t : Term Prim Γ a) :
    (compileRealization meaning t).recover = compile (target Prim meaning) t :=
  Erased.out_mk _

/-- For a fixed primitive meaning, the arbitrary-tail certificate forces the
specification from code. This is logical uniqueness, not runtime extraction. -/
theorem Certified.eq_of_code_eq {B : Type} {Prim : Ty → Ty → Type}
    {meaning : {a b : Ty} → Prim a b → Val B a → Val B b}
    {f g : Certified Prim meaning a b} (h : f.code = g.code) : f = g := by
  have hs : f.spec = g.spec := by
    funext x
    have hf := f.correct [] x ()
    rw [h, g.correct] at hf
    exact (congrArg Prod.fst hf).symm
  cases f; cases g; cases h; cases hs; rfl

@[simp] theorem Program.append_nil (p : Program Prim a s b t) : p.append .nil = p := by
  induction p with
  | nil => rfl
  | cons i p ih => exact congrArg (Program.cons i) ih

theorem Program.append_assoc (p : Program Prim a s b t) (q : Program Prim b t c u)
    (r : Program Prim c u d v) : (p.append q).append r = p.append (q.append r) := by
  induction p with
  | nil => rfl
  | cons i p ih => exact congrArg (Program.cons i) (ih q)

namespace CodeRealization
variable {B : Type} {Prim : Ty → Ty → Type}
variable {meaning : {a b : Ty} → Prim a b → Val B a → Val B b}

@[macro_inline] def retain (f : Certified Prim meaning a b) : CodeRealization meaning a b :=
  ⟨Erased.mk f, f.code, by simp⟩

@[simp] theorem recover_retain (f : Certified Prim meaning a b) :
    (retain f).recover = f := Erased.out_mk _

@[simp] theorem retain_recover (r : CodeRealization meaning a b) :
    retain r.recover = r := by
  apply Realization.ext
  · simp [retain, Realization.recover]
  · exact r.correct.symm

@[macro_inline] def ident (a : Ty) : CodeRealization meaning a a :=
  ⟨Erased.mk (Certified.ident a), fun _ => .nil, by simp [Certified.ident]⟩

@[macro_inline] def comp (g : CodeRealization meaning b c) (f : CodeRealization meaning a b) :
    CodeRealization meaning a c where
  model := Erased.mk (Certified.comp g.model.out f.model.out)
  value s := (f.value s).append (g.value s)
  correct := by simp only [Erased.out_mk]; rw [f.correct, g.correct]; rfl

@[simp] theorem recover_comp (g : CodeRealization meaning b c) (f : CodeRealization meaning a b) :
    (comp g f).recover = Certified.comp g.recover f.recover := Erased.out_mk _

/-- Execution preserves the entire arbitrary tail, not just the accumulator. -/
theorem correct_run (f : CodeRealization meaning a b) (s : List Ty)
    (x : Val B a) (z : Stack B s) :
    run meaning (f.value s) (x, z) = (f.recover.spec x, z) := by
  rw [f.correct]
  exact f.model.out.correct s x z

theorem eq_of_value_eq {f g : CodeRealization meaning a b} (h : f.value = g.value) : f = g := by
  apply Realization.ext
  · apply Certified.eq_of_code_eq
    rw [← f.correct, ← g.correct, h]
  · exact h

theorem comp_ident (f : CodeRealization meaning a b) : comp f (ident a) = f := by
  apply eq_of_value_eq
  rfl

theorem ident_comp (f : CodeRealization meaning a b) : comp (ident b) f = f := by
  apply eq_of_value_eq
  funext s
  exact Program.append_nil _

theorem comp_assoc (h : CodeRealization meaning c d) (g : CodeRealization meaning b c)
    (f : CodeRealization meaning a b) : comp h (comp g f) = comp (comp h g) f := by
  apply eq_of_value_eq
  funext s
  exact Program.append_assoc _ _ _

/-- Equality of selected code; runtime representation/cost equality is not asserted. -/
theorem comp_value (g : CodeRealization meaning b c) (f : CodeRealization meaning a b) :
    (comp g f).value = fun s => (f.value s).append (g.value s) := rfl

end CodeRealization

/-- Full original certificate as index, with exactly the same selected code. -/
structure IndexedCode {B : Type} {Prim : Ty → Ty → Type}
    {meaning : {a b : Ty} → Prim a b → Val B a → Val B b}
    (model : Certified Prim meaning a b) where
  value : ∀ s, Program Prim a s b s
  correct : value = model.code

namespace IndexedCode
variable {B : Type} {Prim : Ty → Ty → Type}
variable {meaning : {a b : Ty} → Prim a b → Val B a → Val B b}

@[macro_inline] def ofTerm (meaning : {a b : Ty} → Prim a b → Val B a → Val B b)
    (t : Term Prim Γ a) : IndexedCode (compile (target Prim meaning) t) :=
  ⟨compileCode t, compile_code_independent unitMeaning meaning t⟩

@[macro_inline] def toRealization {f : Certified Prim meaning a b} (r : IndexedCode f) :
    CodeRealization meaning a b := ⟨Erased.mk f, r.value, by simpa using r.correct⟩

/-- Ordinary composition is retained for comparison with its staged presentation. -/
def comp {g : Certified Prim meaning b c} {f : Certified Prim meaning a b}
    (rg : IndexedCode g) (rf : IndexedCode f) : IndexedCode (Certified.comp g f) :=
  ⟨fun s => (rf.value s).append (rg.value s), by rw [rf.correct, rg.correct]; rfl⟩

@[macro_inline] def stagedComp {g : Certified Prim meaning b c} {f : Certified Prim meaning a b}
    (rg : IndexedCode g) (rf : IndexedCode f) : IndexedCode (Certified.comp g f) :=
  ⟨fun s => (rf.value s).append (rg.value s), by rw [rf.correct, rg.correct]; rfl⟩

theorem stagedComp_eq {g : Certified Prim meaning b c} {f : Certified Prim meaning a b}
    (rg : IndexedCode g) (rf : IndexedCode f) : stagedComp rg rf = comp rg rf := rfl

theorem toRealization_comp {g : Certified Prim meaning b c} {f : Certified Prim meaning a b}
    (rg : IndexedCode g) (rf : IndexedCode f) :
    (comp rg rf).toRealization = CodeRealization.comp rg.toRealization rf.toRealization := by
  apply Realization.ext
  · simp [toRealization, comp, CodeRealization.comp]
  · rfl
end IndexedCode

noncomputable def CodeRealization.toIndexed {B : Type} {Prim : Ty → Ty → Type}
    {meaning : {a b : Ty} → Prim a b → Val B a → Val B b}
    (r : CodeRealization meaning a b) : IndexedCode r.recover := ⟨r.value, r.correct⟩

theorem CodeRealization.indexed_roundtrip {B : Type} {Prim : Ty → Ty → Type}
    {meaning : {a b : Ty} → Prim a b → Val B a → Val B b}
    (r : CodeRealization meaning a b) : r.toIndexed.toRealization = r := by
  apply Realization.ext
  · simp [CodeRealization.toIndexed, IndexedCode.toRealization, Realization.recover]
  · rfl

/-- Supply primitive execution evidence once; source correctness is reused. -/
theorem compileCode_correct_of {B : Type} {Prim : Ty → Ty → Type}
    (meaning execute : {a b : Ty} → Prim a b → Val B a → Val B b)
    (h : ∀ {a b} (p : Prim a b) x, execute p x = meaning p x)
    (t : Term Prim Γ a) (s : List Ty) (ρ : Val B (context Γ)) (z : Stack B s) :
    run execute (compileCode t s) (ρ, z) = (eval meaning t ρ, z) := by
  have he : @execute = @meaning := by funext a b p x; exact h p x
  rw [he]
  exact compileCode_correct meaning t s ρ z
end StackMachine

