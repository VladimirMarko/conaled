import Applications.Geometry.ShortPresentation
import Applications.Geometry.FoundationLaurent
import Applications.Matroid.FoundationComparison

/-! # Weak realization bands over their foundations -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.WeakFoundation
open Coefficients ExchangeNormalization PluckerBand.Realization PluckerBand.WeakRealization
open CategoryTheory
universe u
variable {E : Type u} [Finite E] {M : _root_.Matroid E}
  {i : Fin M.eRank.toNat → E} (hE : M.E = Set.univ) (hi : i ∈ bases M)
  (c : Choice M M.eRank.toNat)

abbrev foundationBand := BandCat.of (Carrier hE hi c)
abbrev realizationBand := BandCat.of (Universal hE hi)

local notation "S" => UniversalIdyll hE hi
local notation "B" => StrongFoundation.Carrier hE hi c

def comparisonBase : Hom (Carrier hE hi c) B := ShortNull.forget B

private theorem cancel : (comparison hE hi).comp (inverse hE hi) = ShortNull.forget S := by
  rw [← forget_shortComparison,Hom.comp_assoc,
    (right hE hi),Hom.comp_id]

/-- Transport the short-generated presentation to the actual weak universal band. -/
def presentation : LaurentBand.Presentation (foundationBand hE hi c) c.Nonroot
    (realizationBand hE hi) :=
  let p := LaurentBand.Presentation.short (A := B) (X := S)
    (StrongFoundation.presentation hE hi c)
  p.transport (shortComparison hE hi) (inverse hE hi)
    (left hE hi)
    (right hE hi)

theorem presentation_base : (presentation hE hi c).base = inclusion hE hi c := rfl

theorem project_unit (x : c.Nonroot) :
    (project hE hi c).onUnits ((presentation hE hi c).unit x) = 1 := by
  have he : (project hE hi c).comp (inverse hE hi) =
      ShortNull.map (StrongFoundation.project hE hi c) := by
    rw [project,Hom.comp_assoc,right,Hom.comp_id]
  exact (congrArg (fun f : Hom (ShortNull S) (Carrier hE hi c) ↦
    f.onUnits (StrongFoundation.parameterUnit hE hi c x)) he).trans
      (StrongFoundation.parameter_project hE hi c x)

def laurentIso {n : ℕ} (e : Fin n ≃ c.Nonroot) :
    LaurentBand.tower (foundationBand hE hi c) n ≅ realizationBand hE hi :=
  (LaurentBand.presentation _ e).iso (presentation hE hi c)

theorem comparison_base :
    (comparison hE hi).comp (presentation hE hi c).base =
      (StrongFoundation.inclusion hE hi c).comp (comparisonBase hE hi c) := by
  change (comparison hE hi).comp ((inverse hE hi).comp
    (ShortNull.map (StrongFoundation.inclusion hE hi c))) = _
  rw [← Hom.comp_assoc,cancel]
  rfl

theorem comparison_unit (x : c.Nonroot) :
    (comparison hE hi).onUnits ((presentation hE hi c).unit x) =
      StrongFoundation.parameterUnit hE hi c x := by
  exact congrArg (fun f : Hom (ShortNull S) S ↦ f.onUnits
    (StrongFoundation.parameterUnit hE hi c x)) (cancel hE hi)

end Applications.Matroid.WeakFoundation
