import Applications.Stack.Traversal
import Applications.Resources.FoldCompiler

/-! Price a compiled block without reducing its instruction sequence. -/
namespace StackMachine.Traversal
open FirstOrderCompiler
open Resources.FoldCompiler (bodyCost)

variable {P : Ty → Ty → Type} {B : Type} (op : {a b : Ty} → P a b → Val B a → Val B b)

theorem calls_append (p : Program P a s b t) (q : Program P b t c u) :
    calls (p.append q) = calls p + calls q := by
  induction p with
  | nil => exact (Nat.zero_add _).symm
  | cons i p ih => rw [Program.append, calls, ih, calls, Nat.add_assoc]

theorem calls_pair (f : Certified P op a b) (g : Certified P op a c) (s : List Ty) :
    calls ((Certified.pair f g).code s) =
      calls (f.code (c :: s)) + calls (g.code (a :: s)) := by
  simp only [Certified.pair, Certified.comp, Certified.first, Certified.second,
    Certified.swap, Certified.dup, calls_append, calls, charge, Nat.zero_add, Nat.add_zero]
  exact Nat.add_comm _ _

theorem calls_comp (g : (target P op).Hom b c) (f : (target P op).Hom a b) (s : List Ty) :
    calls (((target P op).comp g f).code s) = calls (f.code s) + calls (g.code s) :=
  calls_append _ _

theorem calls_var (v : Var Γ a) (s : List Ty) :
    calls ((compileVar (target P op) v).code s) = 0 := by
  induction v with
  | here => rfl
  | there v ih =>
    rw [compileVar, calls_comp, ih]
    rfl

theorem calls_compile (t : Term P Γ a) (s : List Ty) :
    calls ((compile (target P op) t).code s) = bodyCost (fun _ => 1) t := by
  induction t generalizing s with
  | var v => exact calls_var op v s
  | unit => rfl
  | pair u v hu hv =>
    rw [compile, bodyCost]
    exact (calls_pair op _ _ s).trans (congrArg₂ Nat.add (hu _) (hv _))
  | fst t ih | snd t ih | prim _ t ih =>
    rw [compile, bodyCost, calls_comp, ih]
    rfl
  | letE t u ht hu =>
    rw [compile, bodyCost, calls_comp, hu]
    have h := calls_pair op (Certified.ident _) (compile (target P op) t) s
    exact congrArg (· + _) (h.trans ((Nat.zero_add _).trans (ht _)))

theorem calls_lower (op : FirstOrderCompiler.Traversal.Meaning P) (t : Term P Γ a) : calls (lower op t) = bodyCost (fun _ => 1) t :=
  calls_compile op t []

end StackMachine.Traversal
