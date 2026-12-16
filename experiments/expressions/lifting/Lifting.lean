import Examples.BindingLibrary

set_option autoImplicit false
set_option warningAsError true

namespace SquareKit.Author

/-- Each child can change the variable type, even through zero slots. -/
theorem structural (S : Binding) (P : ∀ V : Type, Raw S V → Prop) (X : Type) (e : Raw S X) :
    (∀ (V : Type) (x : V), P V (.var x)) →
    (∀ (V : Type) (z : S.Symbol) (a : ∀ i, Children S V z i),
      (∀ i, P (Extended (S.binds z i) V) (a i)) → P V (.app z a)) →
    P X e :=
  DependentTheoryMaps.Expr.recOn e

theorem extend_related (A B : Type) (R : A → B → Prop) (V : Type)
    (p : V → A) (q : V → B) (h : ∀ x, R (p x) (q x)) (n : Nat)
    (u : Fin n → A) (v : Fin n → B) (k : ∀ i, R (u i) (v i)) :
    ∀ j : Extended n V, R (Sum.elim u p j) (Sum.elim v q j) :=
  fun j => Sum.recOn j k h

end SquareKit.Author
