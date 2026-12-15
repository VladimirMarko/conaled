import Applications.Stack.MeasuredRealization

/-! The existing compiler has a stronger cost property than the
arbitrary-tail result law by itself implies. -/
namespace StackMachine
open FirstOrderCompiler

variable {P : Ty → Ty → Type} {B : Type} {Γ : Ctx} {a b c : Ty}
  {op : {a b : Ty} → P a b → Val B a → Val B b}

namespace Certified

def Uniform (f : Certified P op a b) : Prop :=
  ∀ s t, (f.code s).instructions = (f.code t).instructions

theorem Uniform.comp {f : Certified P op a b} {g : Certified P op b c}
    (hf : f.Uniform) (hg : g.Uniform) : (g.comp f).Uniform := by
  intro s t
  simp only [Certified.comp, Program.instructions_append, hf s t, hg s t]

theorem Uniform.first {f : Certified P op a b} (hf : f.Uniform) (c : Ty) :
    (f.first c).Uniform := by
  intro s t
  simp only [Certified.first, Program.instructions, Program.instructions_append,
    hf (c :: s) (c :: t)]

theorem Uniform.pair {f : Certified P op a b} {g : Certified P op a c}
    (hf : f.Uniform) (hg : g.Uniform) : (Certified.pair f g).Uniform :=
  Uniform.comp (Uniform.comp (fun _ _ => rfl)
    (Uniform.comp (Uniform.comp (fun _ _ => rfl) (hg.first _)) (fun _ _ => rfl))) (hf.first _)

end Certified

open Certified (Uniform)

theorem uniform_var (op : {a b : Ty} → P a b → Val B a → Val B b) (v : Var Γ a) :
    (compileVar (target P op) v).Uniform := by
  induction v with
  | here => exact fun _ _ => rfl
  | there _ ih => exact Uniform.comp (fun _ _ => rfl) ih

theorem uniform_compile (op : {a b : Ty} → P a b → Val B a → Val B b) (t : Term P Γ a) :
    (compile (target P op) t).Uniform := by
  induction t with
  | var v => exact uniform_var op v
  | unit => exact fun _ _ => rfl
  | pair _ _ h k => exact h.pair k
  | fst _ h | snd _ h | prim _ _ h => exact h.comp (fun _ _ => rfl)
  | letE _ _ h k => exact (Uniform.pair (fun _ _ => rfl) h).comp k

theorem uniform_code (e : Term P Γ a) (s t : List Ty) :
    (compileCode e s).instructions = (compileCode e t).instructions :=
  uniform_compile unitMeaning e s t

/-- A pair adds duplication, two push/pop pairs and two swaps. -/
theorem Certified.Uniform.pair_instructions {x : Certified P op a b} {y : Certified P op a c}
    (ux : x.Uniform) (uy : y.Uniform) (s : List Ty) :
    ((Certified.pair x y).code s).instructions =
      (x.code s).instructions + (y.code s).instructions + 7 := by
  simp only [Certified.comp, Certified.pair, Certified.first, Certified.second,
    Certified.dup, Certified.swap, Program.instructions_append,
    Program.instructions, ux (c :: s) s, uy (a :: s) s]
  omega

theorem instructions_letE (op : {i j : Ty} → P i j → Val B i → Val B j)
    (p : Term P Γ a) (b : Term P (a :: Γ) c) (s : List Ty) :
    ((compile (target P op) (.letE p b)).code s).instructions =
      ((compile (target P op) p).code s).instructions + 7 +
      ((compile (target P op) b).code s).instructions := by
  have h := Certified.Uniform.pair_instructions
    (x := Certified.ident (context Γ)) (fun _ _ => rfl) (uniform_compile op p) s
  exact (Program.instructions_append _ _).trans
    (congrArg (· + ((compile (target P op) b).code s).instructions)
      (h.trans (congrArg (· + 7) (Nat.zero_add _))))

theorem instructions_binary (op : {i j : Ty} → P i j → Val B i → Val B j)
    (p : P (.prod a b) c) (x : Term P Γ a) (y : Term P Γ b) (s : List Ty) :
    ((compile (target P op) (.prim p (.pair x y))).code s).instructions =
      ((compile (target P op) x).code s).instructions +
      ((compile (target P op) y).code s).instructions + 8 := by
  have h := (uniform_compile op x).pair_instructions (uniform_compile op y) s
  exact (Program.instructions_append _ _).trans
    ((congrArg (· + 1) h).trans (Nat.add_assoc _ 7 1))
end StackMachine
