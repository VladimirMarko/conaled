import SquareKit.SmoothCoordinateAlgebra
import SquareKit.SmoothPresentationCategory

/-! A finite presentation for the coproduct of two presented smooth algebras. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.SmoothPresentationSite.SumCode
open SmoothAlgebra Coordinates

variable (A B : Code)
variable {C : Type*} [CommRing C] [Algebra ℝ C] [Structure C]

def sum : Code where
  arity := A.arity + B.arity
  relations := A.relations + B.relations
  equations := Fin.append (left A.arity B.arity ∘ A.equations)
    (right A.arity B.arity ∘ B.equations)

abbrev quotient (P : Code) : Hom (freeAlgebra P.arity) (Carrier P) :=
  Presentation.projection P.equations

private def descend (P : Code) (h : Hom (freeAlgebra P.arity) C)
    (zero : ∀ i, h (P.equations i) = 0) : Hom (Carrier P) C :=
  SmoothAlgebra.Quotient.lift (Presentation.ideal P.equations) h (by
    have sub : Presentation.ideal P.equations ≤ RingHom.ker h.toAlgHom := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact zero i
    exact fun _ hx => sub hx)

def inl : Hom (Carrier A) (Carrier (sum A B)) :=
  descend A ((quotient (sum A B)).comp (left A.arity B.arity)) fun i => by
    have h := Presentation.relation_zero (sum A B).equations (i.castAdd B.relations)
    simp only [sum,Fin.append_left,Function.comp_apply] at h
    exact h

def inr : Hom (Carrier B) (Carrier (sum A B)) :=
  descend B ((quotient (sum A B)).comp (right A.arity B.arity)) fun i => by
    have h := Presentation.relation_zero (sum A B).equations (i.natAdd A.relations)
    simp only [sum,Fin.append_right,Function.comp_apply] at h
    exact h

variable {A B} (f : Hom (Carrier A) C) (g : Hom (Carrier B) C)

def copair : Hom (Carrier (sum A B)) C :=
  descend (sum A B) (pair (f.comp (quotient A)) (g.comp (quotient B))) (by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [sum,Fin.append_left,Function.comp_apply]
      have h := congrArg (fun k : Hom (freeAlgebra A.arity) C => k (A.equations j))
        (pair_left (f.comp (quotient A)) (g.comp (quotient B)))
      exact h.trans ((congrArg f (Presentation.relation_zero _ j)).trans (map_zero f.toAlgHom))
    · simp only [sum,Fin.append_right,Function.comp_apply]
      have h := congrArg (fun k : Hom (freeAlgebra B.arity) C => k (B.equations j))
        (pair_right (f.comp (quotient A)) (g.comp (quotient B)))
      exact h.trans ((congrArg g (Presentation.relation_zero _ j)).trans (map_zero g.toAlgHom)))

theorem copair_left : (copair f g).comp (inl A B) = f := by
  apply Quotient.unique
  exact pair_left (f.comp (quotient A)) (g.comp (quotient B))

theorem copair_right : (copair f g).comp (inr A B) = g := by
  apply Quotient.unique
  exact pair_right (f.comp (quotient A)) (g.comp (quotient B))

theorem unique (k : Hom (Carrier (sum A B)) C)
    (hl : k.comp (inl A B) = f) (hr : k.comp (inr A B) = g) : k = copair f g := by
  apply Quotient.unique
  exact pair_unique (f.comp (quotient A)) (g.comp (quotient B)) (k.comp (quotient (sum A B)))
    (congrArg (fun h => Hom.comp h (quotient A)) hl)
    (congrArg (fun h => Hom.comp h (quotient B)) hr)

end SquareKit.SmoothPresentationSite.SumCode
