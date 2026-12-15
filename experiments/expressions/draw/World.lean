import Examples.BindingLibrary

namespace OpenFold
open SquareKit.Author

structure Target where
  Scope : Type
  Change : Scope → Scope → Type
  Slot : Scope → Type
  Result : Scope → Type
  move : ∀ {g d}, Change g d → Slot g → Slot d
  read : ∀ {g}, Slot g → Result g

variable {S : Binding} (T : Target)

abbrev ChildrenAt (S : Binding) (g : T.Scope) (s : S.Symbol) :=
  ∀ i : Fin (S.arity s), (d : T.Scope) → T.Change g d →
    (Fin (S.binds s i) → T.Slot d) → T.Result d

abbrev Action (S : Binding) :=
  ∀ (g : T.Scope) (s : S.Symbol), ChildrenAt T S g s → T.Result g

def lower (a : Action T S) : ∀ {V : Type} {g : T.Scope}, (V → T.Slot g) → Raw S V → T.Result g
  | _, _, env, .var x => T.read (env x)
  | _, g, env, .app s xs => a g s fun i _ r ys =>
      lower a (Sum.elim ys (fun x => T.move r (env x))) (xs i)

structure Comparison (A : Type) where
  Env : T.Scope → Type
  Agrees : ∀ {g d}, Env g → T.Change g d → Env d → Prop
  Value : ∀ {g}, Env g → A → T.Slot g → Prop
  Related : ∀ {g}, Env g → A → T.Result g → Prop
  stable : ∀ {g d} {u : Env g} {v : Env d} {r : T.Change g d} {x y},
    Agrees u r v → Value u x y → Value v x (T.move r y)
  lookup : ∀ {g} {u : Env g} {x y}, Value u x y → Related u x (T.read y)

variable {T} {A : Type} (C : Comparison T A)

def Local (a : ActionOn S A) (b : Action T S) (s : S.Symbol) :=
  ∀ g (ρ : C.Env g) (p : Inputs S A s) (q : ChildrenAt T S g s),
    (∀ i d r (τ : C.Env d), C.Agrees ρ r τ →
      ∀ x y, (∀ j, C.Value τ (x j) (y j)) → C.Related τ (p i x) (q i d r y)) →
    C.Related ρ (a s p) (b g s q)

theorem transfer (a : ActionOn S A) (b : Action T S) (h : ∀ s, Local C a b s)
    {V : Type} {g : T.Scope} (ρ : C.Env g) (u : V → A) (v : V → T.Slot g)
    (inputs : ∀ x, C.Value ρ (u x) (v x)) (t : Raw S V) :
    C.Related ρ (meaningOf S A a V u t) (lower T b v t) := by
  induction t generalizing g with
  | var x => exact C.lookup (inputs x)
  | app s xs ih =>
    unfold meaningOf
    rw [SquareKit.DependentPairJudgments.Contextual.Algebra.eval, lower]
    apply h s
    intro i d r τ e x y l
    apply ih i
    rintro (j|k)
    · exact l j
    · exact C.stable e (inputs k)

end OpenFold
