import SquareKit.FirstOrderContext

/-! A finite nest of traversals. Each bound can mention every earlier index.
The same shape holds source terms or compiled instructions. -/
namespace FirstOrderCompiler.Traversal
open Term (Sub liftSub)

inductive Plan (S : Ctx → Ty → Type) : Ctx → Ty → Nat → Type where
  | emit : S Γ b → Plan S Γ b 0
  | collect : S Γ .base → Plan S (.base :: Γ) b n → Plan S Γ b (n+1)

variable {S T : Ctx → Ty → Type} {Γ Δ : Ctx} {b : Ty} {n : Nat}

def Plan.map (f : ∀ {Γ b}, S Γ b → T Γ b) :
    {Γ : Ctx} → {n : Nat} → Plan S Γ b n → Plan T Γ b n
  | _, _, .emit u => .emit (f u)
  | _, _, .collect p rest => .collect (f p) (rest.map f)

/-- Only the nesting depth and leaf type are static. -/
def Values (b : Ty) : Nat → Type
  | 0 => Val Nat b
  | n+1 => Array (Values b n)

variable {P : Ty → Ty → Type}
abbrev Query (P : Ty → Ty → Type) := Plan (Term P)

def subst : {Γ Δ : Ctx} → {n : Nat} → Sub P Γ Δ → Query P Γ b n → Query P Δ b n
  | _, _, _, s, .emit u => .emit (Term.subst s u)
  | _, _, _, s, .collect p rest => .collect (Term.subst s p) (subst (liftSub s) rest)

abbrev Meaning (P : Ty → Ty → Type) := {a b : Ty} → P a b → Val Nat a → Val Nat b

variable (op : Meaning P)

def denote : {Γ : Ctx} → {n : Nat} → Query P Γ b n → Val Nat (context Γ) → Values b n
  | _, _, .emit u, ρ => eval op u ρ
  | _, _, .collect p rest, ρ =>
    Array.ofFn (fun i : Fin (eval op p ρ) => denote rest (ρ, i.val))

theorem denote_subst (s : Sub P Γ Δ) (q : Query P Γ b n) (ρ : Val Nat (context Δ)) :
    denote op (subst s q) ρ = denote op q (Sub.pull op s ρ) := by
  induction q generalizing Δ with
  | emit u => exact Sub.eval_substitution op s u ρ
  | collect p rest ih =>
    rw [subst, denote, denote, Sub.eval_substitution op s p ρ]
    congr 1
    funext i
    rw [ih, Sub.pull_lift]

theorem subst_ident (q : Query P Γ b n) : subst Sub.ident q = q := by
  induction q with
  | emit u => rw [subst, Term.subst_ident]
  | collect p rest ih => rw [subst, Term.subst_ident, Term.liftSub_ident, ih]

theorem subst_comp {Θ : Ctx} (s : Sub P Γ Δ) (t : Sub P Δ Θ) (q : Query P Γ b n) :
    subst t (subst s q) = subst (Sub.comp s t) q := by
  induction q generalizing Δ Θ with
  | emit u => rw [subst, subst, Term.subst_comp, subst]
  | collect p rest ih =>
    rw [subst, subst, Term.subst_comp, ih, Term.liftSub_comp, subst]

end FirstOrderCompiler.Traversal
