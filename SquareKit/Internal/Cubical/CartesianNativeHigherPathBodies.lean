import SquareKit.Internal.Cubical.CartesianNativeFourCellPasting

/-! Whole three-path bodies and square assembly with exact boundary computations.
Assembly and projection recover the supplied square. -/
set_option autoImplicit false
set_option warningAsError true

namespace SquareKit.Cubical.Cartesian.RelativeComparison
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A : Family Γ} {a b : Term A}
    {p q : Term (homogeneousPath A a b)}
    {H K : Term (homogeneousPath (homogeneousPath A a b) p q)}
    (Ω : Term (homogeneousPath (homogeneousPath (homogeneousPath A a b) p q) H K))
noncomputable def threeBody := pathApp (Term.map
    (EquivalenceFamilies.homogeneousReindexIso A a b
      (projection (interval (total (interval Γ))) ≫ projection (interval Γ))).hom
    (squareBody Ω))
theorem threeBody_left : Term.reindex (threeBody Ω) (endpointSub (total (interval (total (interval Γ)))) false) =
    Term.reindex a (projection (interval (total (interval Γ))) ≫ projection (interval Γ)) := pathApp_zero _
theorem threeBody_right : Term.reindex (threeBody Ω) (endpointSub (total (interval (total (interval Γ)))) true) =
    Term.reindex b (projection (interval (total (interval Γ))) ≫ projection (interval Γ)) := pathApp_one _
theorem threeBody_start : Term.reindex (threeBody Ω)
    (liftSub (interval (total (interval (total (interval Γ))))) (endpointSub (total (interval Γ)) false)) =
    Term.reindex (pathApp p) (liftSub (interval Γ) (projection (interval Γ))) := by
  exact congrArg (fun t => pathApp (Term.map
    (EquivalenceFamilies.homogeneousReindexIso A a b (projection (interval Γ))).hom t))
    (squareBody_start Ω)
theorem threeBody_finish : Term.reindex (threeBody Ω)
    (liftSub (interval (total (interval (total (interval Γ))))) (endpointSub (total (interval Γ)) true)) =
    Term.reindex (pathApp q) (liftSub (interval Γ) (projection (interval Γ))) := by
  exact congrArg (fun t => pathApp (Term.map
    (EquivalenceFamilies.homogeneousReindexIso A a b (projection (interval Γ))).hom t))
    (squareBody_finish Ω)
theorem threeBody_zero : Term.reindex (threeBody Ω)
    (liftSub (interval (total (interval (total (interval Γ)))))
      (liftSub (interval (total (interval Γ))) (endpointSub Γ false))) = squareBody H := by
  exact congrArg (fun t => pathApp (Term.map
    (EquivalenceFamilies.homogeneousReindexIso A a b (projection (interval Γ))).hom t))
    (squareBody_zero Ω)
theorem threeBody_one : Term.reindex (threeBody Ω)
    (liftSub (interval (total (interval (total (interval Γ)))))
      (liftSub (interval (total (interval Γ))) (endpointSub Γ true))) = squareBody K := by
  exact congrArg (fun t => pathApp (Term.map
    (EquivalenceFamilies.homogeneousReindexIso A a b (projection (interval Γ))).hom t))
    (squareBody_one Ω)
end SquareKit.Cubical.Cartesian.RelativeComparison

namespace SquareKit.Cubical.Cartesian.RelativeComparison
open CategoryTheory
universe u
theorem pathApp_eq_of_squareBody_eq {Γ : Context.{u}} {A : Family Γ} {a b : Term A}
    {p q r s : Term (homogeneousPath A a b)}
    (H : Term (homogeneousPath (homogeneousPath A a b) p q))
    (K : Term (homogeneousPath (homogeneousPath A a b) r s))
    (h : squareBody H = squareBody K) : pathApp H = pathApp K := by
  apply Term.map_injective_of_iso (EquivalenceFamilies.homogeneousReindexIso A a b (projection (interval Γ)))
  exact pathApp_injective h
end SquareKit.Cubical.Cartesian.RelativeComparison

namespace SquareKit.Cubical.Cartesian.RelativeComparison
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A : Family Γ} {a b : Term A}
    {p q : Term (homogeneousPath A a b)}
    (t : Term (reindex A (projection (interval (total (interval Γ))) ≫ projection (interval Γ))))
    (hl : Term.reindex t (endpointSub (total (interval Γ)) false) = Term.reindex a (projection (interval Γ)))
    (hr : Term.reindex t (endpointSub (total (interval Γ)) true) = Term.reindex b (projection (interval Γ)))
    (h₀ : Term.reindex t (liftSub (interval (total (interval Γ))) (endpointSub Γ false)) = pathApp p)
    (h₁ : Term.reindex t (liftSub (interval (total (interval Γ))) (endpointSub Γ true)) = pathApp q)
noncomputable def innerBody : Term (homogeneousPath (reindex A (projection (interval Γ)))
    (Term.reindex a (projection (interval Γ))) (Term.reindex b (projection (interval Γ)))) :=
  pathLam t hl hr
noncomputable def outerBody : Term (reindex (homogeneousPath A a b) (projection (interval Γ))) :=
  NativeWhiskering.unreindex (projection (interval Γ)) (innerBody t hl hr)
include h₀ in
theorem outerBody_zero : Term.reindex (outerBody t hl hr) (endpointSub Γ false) = p := by
  have hs := NativeWhiskering.unreindex_reindex (A := A) (a := a) (b := b)
    (projection (interval Γ)) (endpointSub Γ false) (innerBody t hl hr)
  have hi := NativeWhiskering.unreindex_id
    (homogeneousReindex (innerBody t hl hr) (endpointSub Γ false))
  exact hs.trans (hi.trans (pathApp_injective h₀))
include h₁ in
theorem outerBody_one : Term.reindex (outerBody t hl hr) (endpointSub Γ true) = q := by
  have hs := NativeWhiskering.unreindex_reindex (A := A) (a := a) (b := b)
    (projection (interval Γ)) (endpointSub Γ true) (innerBody t hl hr)
  have hi := NativeWhiskering.unreindex_id
    (homogeneousReindex (innerBody t hl hr) (endpointSub Γ true))
  exact hs.trans (hi.trans (pathApp_injective h₁))
noncomputable def ofSquareBody : Term (homogeneousPath (homogeneousPath A a b) p q) :=
  pathLam (outerBody t hl hr) (outerBody_zero t hl hr h₀) (outerBody_one t hl hr h₁)
theorem squareBody_ofSquareBody : squareBody (ofSquareBody t hl hr h₀ h₁) = t := by
  exact congrArg pathApp (Term.map_iso_roundtrip
    (EquivalenceFamilies.homogeneousReindexIso A a b (projection (interval Γ))).symm
    (innerBody t hl hr))


theorem ofSquareBody_squareBody (K : Term (homogeneousPath (homogeneousPath A a b) p q)) :
    ofSquareBody (squareBody K) (squareBody_start K) (squareBody_finish K)
      (squareBody_zero K) (squareBody_one K) = K := by
  apply pathApp_injective
  apply Term.map_injective_of_iso (EquivalenceFamilies.homogeneousReindexIso A a b (projection (interval Γ)))
  exact pathApp_injective (squareBody_ofSquareBody (squareBody K)
    (squareBody_start K) (squareBody_finish K) (squareBody_zero K) (squareBody_one K))
end SquareKit.Cubical.Cartesian.RelativeComparison
