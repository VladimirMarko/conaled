import SquareKit.FirstOrderEquations

namespace FirstOrderCompiler
variable {P : Ty → Ty → Type}

structure Symbol (P : Ty → Ty → Type) where
  src : Ty
  tgt : Ty
  op : P src tgt

instance [∀ a b, DecidableEq (P a b)] : DecidableEq (Symbol P) := by
  rintro ⟨a,b,x⟩ ⟨c,d,y⟩
  by_cases h : a = c
  · subst c
    by_cases e : b = d
    · subst d
      exact if h : x = y then .isTrue (by cases h; rfl) else .isFalse (by simpa using h)
    · exact .isFalse (by simp [e])
  · exact .isFalse (by simp [h])

inductive Raw (α : Type) where
  | var (n : Nat)
  | unit
  | pair (x y : Raw α)
  | fst (b : Ty) (x : Raw α)
  | snd (a : Ty) (x : Raw α)
  | letE (a : Ty) (x y : Raw α)
  | prim (op : α) (x : Raw α)
deriving DecidableEq

def Var.num : Var Γ a → Nat
  | .here => 0
  | .there v => v.num + 1

theorem Var.num_inj (v w : Var Γ a) (h : v.num = w.num) : v = w := by
  induction v <;> cases w <;> simp only [num, Nat.succ.injEq, Nat.add_one, Var.there.injEq] at *
  · exact nomatch h
  · exact nomatch h
  solve_by_elim

def Term.raw : Term P Γ a → Raw (Symbol P)
  | .var v => .var v.num
  | .unit => .unit
  | .pair x y => .pair x.raw y.raw
  | .fst (b := b) x => .fst b x.raw
  | .snd (a := a) x => .snd a x.raw
  | .letE (a := a) x y => .letE a x.raw y.raw
  | .prim op x => .prim ⟨_,_,op⟩ x.raw

theorem Term.raw_inj (x y : Term P Γ a) (h : x.raw = y.raw) : x = y := by
  induction x <;> cases y <;> simp [raw] at h ⊢
  · exact Var.num_inj _ _ h
  all_goals obtain ⟨e,h⟩ := h
  all_goals try subst_vars
  all_goals try obtain ⟨rfl,he⟩ := e
  all_goals try simp only [heq_eq_eq, true_and] at *
  all_goals solve_by_elim (maxDepth := 8) (exfalso := false) [And.intro, And.left, And.right]

variable [∀ a b, DecidableEq (P a b)]

instance : DecidableEq (Term P Γ a) := fun x y =>
  if h : x.raw = y.raw then isTrue (x.raw_inj y h)
  else isFalse fun e => h (congrArg Term.raw e)
instance : DecidableEq (Equation P) := by
  rintro ⟨Γ,a,t,u⟩ ⟨Δ,b,v,w⟩
  by_cases h : Γ = Δ
  · subst Δ
    by_cases e : a = b
    · subst b
      exact if h : t = v ∧ u = w then .isTrue (by obtain ⟨rfl,rfl⟩ := h; rfl) else .isFalse (by simpa using h)
    · exact .isFalse (by simp [e])
  · exact .isFalse (by simp [h])
end FirstOrderCompiler
