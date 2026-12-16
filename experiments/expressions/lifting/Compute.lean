import Examples.BindingLibrary

set_option autoImplicit false
set_option warningAsError true

namespace SquareKit.Author

/-- Compute a result indexed by the current variable type.
An operation may inspect its immediate terms as well as their results. -/
def computeRaw (S : Binding) (F : Type → Type)
    (var : ∀ V : Type, V → F V)
    (app : ∀ (V : Type) (s : S.Symbol),
      (∀ i, Children S V s i) → (∀ i, F (Extended (S.binds s i) V)) → F V) :
    (V : Type) → Raw S V → F V
  | V, .var x => var V x
  | V, .app s a => app V s a fun i => computeRaw S F var app _ (a i)

theorem compute_eq (S : Binding) (F : Type → Type)
    (var : ∀ V : Type, V → F V)
    (app : ∀ (V : Type) (s : S.Symbol),
      (∀ i, Children S V s i) → (∀ i, F (Extended (S.binds s i) V)) → F V)
    (V : Type) (t : Raw S V) :
    computeRaw S F var app V t =
      DependentTheoryMaps.Expr.recOn (motive := fun {W} _ => F W) t
        (fun {W} => var W) (fun {W} => app W) := by
  induction t with
  | var => rfl
  | app s a ih =>
    rw [computeRaw]
    exact congrArg (app _ s a) (funext ih)

end SquareKit.Author
