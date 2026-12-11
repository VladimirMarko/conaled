import SquareKit.Internal.Cubical.CartesianEquivalenceExtension

/-! Whole two-path bodies and their four boundary computations. -/
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RelativeComparison
open CategoryTheory
universe u

section SquareBody
variable {Γ : Context.{u}} {X : Family Γ} {p q : Term X}
  {H K : Term (homogeneousPath X p q)}
  (Ω : Term (homogeneousPath (homogeneousPath X p q) H K))

/-- The entire two-interval body of an arbitrary native path between paths. -/
noncomputable def squareBody : Term (reindex X
    (projection (interval (total (interval Γ))) ≫ projection (interval Γ))) :=
  pathApp (Term.map (EquivalenceFamilies.homogeneousReindexIso X p q
    (projection (interval Γ))).hom (pathApp Ω))

theorem squareBody_start :
    (Term.reindex (squareBody Ω) (endpointSub (total (interval Γ)) false)) =
      (Term.reindex p (projection (interval Γ))) := pathApp_zero _

theorem squareBody_finish :
    (Term.reindex (squareBody Ω) (endpointSub (total (interval Γ)) true)) =
      (Term.reindex q (projection (interval Γ))) := pathApp_one _

theorem squareBody_zero :
    (Term.reindex (squareBody Ω) (liftSub (interval (total (interval Γ))) (endpointSub Γ false))) =
      pathApp H := by
  apply Term.ext
  intro x
  let y := (projection (interval Γ)).mapElements.obj x
  exact congrArg (fun t : Term (homogeneousPath X p q) => (t.val y).val.val (𝟙 y) x.val.2)
    (pathApp_zero Ω)

theorem squareBody_one :
    (Term.reindex (squareBody Ω) (liftSub (interval (total (interval Γ))) (endpointSub Γ true))) =
      pathApp K := by
  apply Term.ext
  intro x
  let y := (projection (interval Γ)).mapElements.obj x
  exact congrArg (fun t : Term (homogeneousPath X p q) => (t.val y).val.val (𝟙 y) x.val.2)
    (pathApp_one Ω)
end SquareBody

end SquareKit.Cubical.Cartesian.RelativeComparison
