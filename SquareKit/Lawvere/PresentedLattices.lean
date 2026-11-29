import SquareKit.Lawvere.Quotients
import SquareKit.Lawvere.Universal

/-! Primitive-symbol tests for subalgebras, congruences and homomorphisms of presented theories. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace SquareKit.Lawvere.Presentation
open Operations CategoryTheory
universe u w
variable (P : Presentation.{u}) {X Y : Type w}

/-- Closure under primitive symbols entails closure under every presented operation. -/
def subalgebraOfSymbols (A : Action P.operations X) (s : Set X)
    (h : ∀ a (x : Fin (P.arity a) → X), (∀ i, x i ∈ s) → A.act (P.symbol a) x ∈ s) :
    A.Subalgebra :=
  Action.Subalgebra.ofClosed s (by
    intro n t x hx
    refine Quotient.inductionOn t ?_
    intro t
    change A.algebra.act (Quotient.mk _ t) x ∈ s
    rw [P.act_mk]
    induction t with
    | leaf i => exact hx i
    | node a ts ih => exact h a _ ih)

@[simp] theorem mem_subalgebraOfSymbols (A : Action P.operations X) (s : Set X)
    (h : ∀ a (x : Fin (P.arity a) → X), (∀ i, x i ∈ s) → A.act (P.symbol a) x ∈ s)
    (x : X) : x ∈ P.subalgebraOfSymbols A s h ↔ x ∈ s := Iff.rfl

/-- Compatibility with primitive symbols entails compatibility with all their composites. -/
def congruenceOfSymbols (A : Action P.operations X) (s : Setoid X)
    (h : ∀ a (x y : Fin (P.arity a) → X), (∀ i, s (x i) (y i)) →
      s (A.act (P.symbol a) x) (A.act (P.symbol a) y)) : A.Congruence :=
  Action.Congruence.ofSetoid s (by
    intro n t x y hxy
    refine Quotient.inductionOn t ?_
    intro t
    change s (A.algebra.act (Quotient.mk _ t) x) (A.algebra.act (Quotient.mk _ t) y)
    rw [P.act_mk, P.act_mk]
    induction t with
    | leaf i => exact hxy i
    | node a ts ih => exact h a _ _ ih)

/-- Reuse the existing primitive-model homomorphism equivalence. -/
def homOfSymbols (A : Action P.operations X) (B : Action P.operations Y) (f : X → Y)
    (h : ∀ a (x : Fin (P.arity a) → X),
      f (A.act (P.symbol a) x) = B.act (P.symbol a) (fun i => f (x i))) :
    A.Hom B :=
  (P.equationCounitIso.app A.algebra).inv ≫
    EquationModel.algebraFunctor.map
      (show P.equationModel A.algebra ⟶ P.equationModel B.algebra from ⟨f, h⟩) ≫
    (P.equationCounitIso.app B.algebra).hom

@[simp] theorem homOfSymbols_apply (A : Action P.operations X) (B : Action P.operations Y)
    (f : X → Y) (h : ∀ a (x : Fin (P.arity a) → X),
      f (A.act (P.symbol a) x) = B.act (P.symbol a) (fun i => f (x i))) (x : X) :
    Action.Hom.function (P.homOfSymbols A B f h) x = f x := rfl

end SquareKit.Lawvere.Presentation
