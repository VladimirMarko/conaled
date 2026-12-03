import SquareKit.SimplicialPresheaf

/-! Full enriched Yoneda clients with independent index and coefficient universes.
The positive-degree control is used through both native mapping presentations. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Opposite SquareKit.SimplicialPresheaf
open scoped Simplicial
namespace Examples.SimplicialPresheaf
universe a b v
variable {C : Type a} [Category.{b} C]

/-- A coefficient simplex of any dimension survives extension and evaluation. -/
theorem arbitraryCoefficient (X : C) (K : SSet.{max a b v})
    (n : SimplexCategoryᵒᵖ) (x : K.obj n) :
    (constantIso X K).hom.app n ((constantIso X K).inv.app n x) = x := by
  simp

/-- The direct enriched end recovers the very same arbitrary coefficients. -/
theorem arbitraryCoefficientEnd (X : C) (K : SSet.{max a b v})
    (n : SimplexCategoryᵒᵖ) (x : K.obj n) :
    (constantDirectIso X K).hom.app n ((constantDirectIso X K).inv.app n x) = x := by
  simp

/-- Every simplicial operator, including faces and degeneracies, commutes with evaluation. -/
theorem operatorEvaluation (X : C) (F : PSh.{a,b,v} (C := C))
    {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m)
    (t : (mapping (repr X) F).obj n) :
    (evaluate X F).app m ((mapping (repr X) F).map f t) =
      (F.obj (op X)).map f ((evaluate X F).app n t) :=
  by simpa only [types_comp_apply] using
    congrArg (fun k ↦ k t) ((evaluate X F).naturality f)

/-- A nondegenerate edge survives the chosen curried mapping construction. -/
theorem positiveDegree (X : C) : edge.{a,b,v} X ∈
    (mapping (SquareKit.SimplicialPresheaf.repr.{a,b,v} X) ((Functor.const Cᵒᵖ).obj Δ[1])).nonDegenerate 1 :=
  edge_nondegenerate X

/-- The competing end construction passes the same non-discreteness test. -/
theorem positiveDegreeEnd (X : C) : directEdge.{a,b,v} X ∈
    (direct (SquareKit.SimplicialPresheaf.repr.{a,b,v} X) ((Functor.const Cᵒᵖ).obj Δ[1])).nonDegenerate 1 :=
  directEdge_nondegenerate X
end Examples.SimplicialPresheaf
