import Examples.InterpretationLaws

/-! Decide exact syntax equality, retaining the types hidden by projections and binders. -/
namespace SquareKit.FiniteTheory.Script
open FirstOrderCompiler
inductive Code where
  | var (k : Nat)
  | unit
  | pair (a b : Code)
  | fst (other : Ty) (x : Code)
  | snd (other : Ty) (x : Code)
  | letE (ty : Ty) (x y : Code)
  | call (ty : Ty) (symbol : Symbol) (x : Code)
  deriving DecidableEq

variable {σ : Vocabulary} {Γ : Ctx} {a b : Ty}

def symbol : Op σ a b → Symbol
  | .call s _ => s

def code : {Γ : Ctx} → {a : Ty} → Term (Op σ) Γ a → Code
  | _, _, .var v => .var (Translation.index v)
  | _, _, .unit => .unit
  | _, _, .pair x y => .pair (code x) (code y)
  | _, _, .fst (b := b) x => .fst b (code x)
  | _, _, .snd (a := a) x => .snd a (code x)
  | _, _, .letE (a := a) x y => .letE a (code x) (code y)
  | _, _, .prim (a := a) p x => .call a (symbol p) (code x)

theorem var_eq (x y : Var Γ a) (h : Translation.index x = Translation.index y) : x = y := by
  induction x with
  | here => cases y <;> simp_all [Translation.index]
  | there x ih =>
    cases y with
    | here => simp [Translation.index] at h
    | there y =>
      simp only [Translation.index, Nat.succ.injEq] at h
      exact congrArg Var.there (ih y h)

theorem op_heq {c d : Ty} (x : Op σ a b) (y : Op σ c d) (h : symbol x = symbol y) : HEq x y := by
  cases x
  cases y
  simp only [symbol] at h
  cases h
  rfl

theorem injective (x y : Term (Op σ) Γ a) (h : code x = code y) : x = y := by
  induction x with
  | var v =>
    cases y <;> simp [code] at h
    exact congrArg Term.var (var_eq _ _ h)
  | unit => cases y <;> simp [code] at h; rfl
  | pair x z i j =>
    cases y <;> simp [code] at h
    rw [i _ h.1,j _ h.2]
  | fst x i =>
    cases y <;> simp [code] at h
    obtain ⟨rfl,e⟩ := h
    rw [i _ e]
  | snd x i =>
    cases y <;> simp [code] at h
    obtain ⟨rfl,e⟩ := h
    rw [i _ e]
  | letE x z i j =>
    cases y <;> simp [code] at h
    obtain ⟨rfl,e,f⟩ := h
    rw [i _ e,j _ f]
  | prim p x i =>
    cases y <;> simp [code] at h
    obtain ⟨rfl,e,f⟩ := h
    rw [eq_of_heq (op_heq _ _ e),i _ f]

def same (x y : Term (Op σ) Γ a) : Decidable (x = y) :=
  decidable_of_iff (code x = code y) ⟨injective x y, congrArg code⟩

end SquareKit.FiniteTheory.Script
