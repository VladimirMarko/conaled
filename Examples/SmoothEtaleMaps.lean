import SquareKit.SmoothEtalePullbackSymmetry
import SquareKit.SmoothDoubledOrigin

/-! Empty cross-dimension and non-Hausdorff controls for smooth étale cancellation. -/
noncomputable section
set_option autoImplicit false
namespace Examples.SmoothEtaleMaps
open CategoryTheory SquareKit SquareKit.ManifoldRealization SquareKit.SmoothEtalePullback
open scoped Manifold ContDiff

local instance : TopologicalSpace PEmpty := ⊥
local instance (n : ℕ) : ChartedSpace (Space n) PEmpty := ChartedSpace.empty _ _

def emptyProjection : PEmpty → Space 1 := PEmpty.elim

theorem emptyProjection_etale (n : ℕ) :
    IsLocalDiffeomorph (modelWithCorners n) (modelWithCorners 1) ∞ emptyProjection :=
  fun x => PEmpty.elim x

def emptyComparison (m n : ℕ) : Diffeomorph (modelWithCorners m) (modelWithCorners n) PEmpty PEmpty ∞ :=
  SquareKit.SmoothEtaleMaps.diffeomorphOver (emptyProjection_etale m) (emptyProjection_etale n)
    id continuous_id Function.bijective_id rfl

theorem emptyProjection_not_surjective : ¬ Function.Surjective emptyProjection := by
  intro h
  obtain ⟨x,_⟩ := h 0
  exact PEmpty.elim x

abbrev doubledEtale := SmoothEtaleGluing.DoubledOrigin.sheets.localDiffeomorph (n := 1)
abbrev DoubledPairs := Model doubledEtale.contMDiff doubledEtale
abbrev swap := swapDiffeomorph doubledEtale doubledEtale

/-- The generic inverse theorem applies to a nontrivial swap over a non-Hausdorff base. -/
def doubledComparison : Diffeomorph (modelWithCorners 1) (modelWithCorners 1) DoubledPairs DoubledPairs ∞ :=
  SquareKit.SmoothEtaleMaps.diffeomorphOver (model_first_localDiffeomorph doubledEtale.contMDiff doubledEtale)
    (model_second_localDiffeomorph doubledEtale doubledEtale)
    swap swap.contMDiff_toFun.continuous swap.bijective rfl

theorem origin_projection (i : Bool) :
    SmoothEtaleGluing.DoubledOrigin.projection (SmoothEtaleGluing.DoubledOrigin.origin i) = 0 := by
  exact congrArg (fun f : TopCat.of (Space 1) ⟶ TopCat.of (Space 1) => f (0 : Space 1))
    (SmoothEtaleGluing.inclusion_projection SmoothEtaleGluing.DoubledOrigin.data
      (fun _ => 𝟙 (TopCat.of (Space 1))) (by intro i j; ext x; rfl) i)

def originPair : DoubledPairs :=
  ⟨(SmoothEtaleGluing.DoubledOrigin.origin false, SmoothEtaleGluing.DoubledOrigin.origin true),
    (origin_projection false).trans (origin_projection true).symm⟩

theorem doubledComparison_nonidentity : (doubledComparison : DoubledPairs → DoubledPairs) ≠ id := by
  intro h
  have he := congrArg (fun q : DoubledPairs => q.val.1) (congrFun h originPair)
  exact SmoothEtaleGluing.DoubledOrigin.origins_ne he.symm

end Examples.SmoothEtaleMaps
