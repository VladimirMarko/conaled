import SquareKit.FirstOrderComparison

/-! Pair two interpretations of the same first-order term. -/
namespace FirstOrderRelations
open FirstOrderCompiler Relational

variable {A B : Type} {P : Ty → Ty → Type} {Γ : Ctx} {a b : Ty}

/-- Pair corresponding leaves while preserving the shape of products. -/
def zipVal : (a : Ty) → Val A a → Val B a → Val (A × B) a
  | .base, x, y => (x, y)
  | .unit, _, _ => ()
  | .prod a b, x, y => (zipVal a x.1 y.1, zipVal b x.2 y.2)

def mapVal (f : A → B) : (a : Ty) → Val A a → Val B a
  | .base, x => f x
  | .unit, _ => ()
  | .prod a b, x => (mapVal f a x.1, mapVal f b x.2)

theorem project (a : Ty) (x : Val A a) (y : Val B a) :
    mapVal Prod.fst a (zipVal a x y) = x ∧ mapVal Prod.snd a (zipVal a x y) = y := by
  induction a with
  | base | unit => exact ⟨rfl, rfl⟩
  | prod a b l r =>
    exact ⟨Prod.ext (l x.1 y.1).1 (r x.2 y.2).1, Prod.ext (l x.1 y.1).2 (r x.2 y.2).2⟩

variable (f : {a b : Ty} → P a b → Val A a → Val A b)
  (g : {a b : Ty} → P a b → Val B a → Val B b)

def pairedMeaning {a b : Ty} (p : P a b) (z : Val (A × B) a) : Val (A × B) b :=
  zipVal b (f p (mapVal Prod.fst a z)) (g p (mapVal Prod.snd a z))

theorem lookup_zip (v : Var Γ a) (x : Val A (context Γ)) (y : Val B (context Γ)) :
    lookup v (zipVal (context Γ) x y) = zipVal a (lookup v x) (lookup v y) := by
  induction v with
  | here => rfl
  | there _ ih => exact ih x.1 y.1

/-- A single paired interpretation evaluates both runs, including their let bindings. -/
theorem eval_zip (t : Term P Γ a) (x : Val A (context Γ)) (y : Val B (context Γ)) :
    eval (pairedMeaning f g) t (zipVal (context Γ) x y) =
      zipVal a (eval f t x) (eval g t y) := by
  induction t with
  | var v => exact lookup_zip v x y
  | unit => rfl
  | pair t u l r => rw [eval, l, r]; rfl
  | fst _ ih | snd _ ih => rw [eval, ih]; rfl
  | letE t u l r =>
    rw [eval, l]
    exact r (x, eval f t x) (y, eval g t y)
  | prim p t ih =>
    rw [eval, ih, pairedMeaning, (project _ _ _).1, (project _ _ _).2]
    rfl

end FirstOrderRelations
