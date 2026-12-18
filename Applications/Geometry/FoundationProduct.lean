import Applications.Geometry.FoundationLaurent
import Applications.Geometry.UnitTorus
import Applications.Geometry.RealizationPoints

/-! # The fixed-support space is a product over the foundation -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.StrongFoundation
open Coefficients ExchangeNormalization PluckerBand.Realization CategoryTheory
open BandAffineMaps BandScheme
universe u
variable {E : Type u} [Finite E] {M : _root_.Matroid E}
  {i : Fin M.eRank.toNat → E} (hE : M.E = Set.univ) (hi : i ∈ bases M)
  (c : Choice M M.eRank.toNat)

abbrev baseSpace := affine (Carrier hE hi c)

def toBase : space i (bases M) ⟶ baseSpace hE hi c :=
  specMap (inclusion hE hi c)

def torusMap : Hom (UnitTorus.algebra c.Nonroot) (UniversalIdyll hE hi) :=
  (UnitTorus.homEquiv c.Nonroot).symm (parameterUnit hE hi c)

def toTorus : space i (bases M) ⟶ UnitTorus.space c.Nonroot :=
  specMap (torusMap hE hi c)

variable {X : BandSpace.Space.{u}} (hX : BandSpace.LocallyAffine X)

theorem torus_values (f : X ⟶ space i (bases M)) :
    UnitTorus.points _ hX (f ≫ toTorus hE hi c) =
      (bandGlobalPull f).onUnits ∘ parameterUnit hE hi c := by
  change UnitTorus.homEquiv _ (bandGlobalPull (f ≫ specMap (torusMap hE hi c))) = _
  rw [bandGlobalPull_target,UnitTorus.homEquiv_natural,torusMap]
  erw [Equiv.apply_symm_apply]

/-- The two projections jointly classify maps from any locally affine space. -/
def productEquiv :
    (X ⟶ space i (bases M)) ≃
      (X ⟶ baseSpace hE hi c) × (X ⟶ UnitTorus.space c.Nonroot) :=
  Equiv.ofBijective (fun f ↦ (f ≫ toBase hE hi c,f ≫ toTorus hE hi c)) (by
    let split := (affineTargetEquiv hX).trans (bandPointSplitting hE hi c)
    let points := Equiv.prodCongr (affineTargetEquiv (B := Carrier hE hi c) hX)
      (UnitTorus.points c.Nonroot hX)
    suffices he : (fun f : X ⟶ space i (bases M) ↦ (f ≫ toBase hE hi c,f ≫ toTorus hE hi c)) =
        ⇑(split.trans points.symm) by exact he.symm ▸ (split.trans points.symm).bijective
    funext f
    apply points.injective
    rw [Equiv.trans_apply,Equiv.apply_symm_apply]
    exact Prod.ext (bandGlobalPull_target f (inclusion hE hi c)) (torus_values hE hi c hX f))

open CategoryTheory.Limits PluckerBand

def productCone :
    BinaryFan (affineBase (Carrier hE hi c)) (affineBase (UnitTorus.algebra c.Nonroot)) :=
  BinaryFan.mk (P := scheme i (bases M)) (toBase hE hi c) (toTorus hE hi c)

/-- A product in the category of band schemes, without affineness of the test scheme. -/
def productLimit : IsLimit (productCone hE hi c) := by
  refine BinaryFan.isLimitMk (fun s ↦
    (productEquiv hE hi c s.pt.locallyAffine).symm (s.fst,s.snd)) ?_ ?_ ?_
  · intro s
    exact congrArg Prod.fst ((productEquiv hE hi c s.pt.locallyAffine).apply_symm_apply
      (s.fst,s.snd))
  · intro s
    exact congrArg Prod.snd ((productEquiv hE hi c s.pt.locallyAffine).apply_symm_apply
      (s.fst,s.snd))
  intro s m h₁ h₂
  exact (productEquiv hE hi c s.pt.locallyAffine).eq_symm_apply.mpr (Prod.ext h₁ h₂)

def normalized : baseSpace hE hi c ⟶ space i (bases M) :=
  specMap (project hE hi c)

theorem normalized_base : normalized hE hi c ≫ toBase hE hi c = 𝟙 _ := by
  unfold normalized toBase
  rw [← specMap_comp,project_inclusion,specMap_id]

theorem normalized_torus (f : X ⟶ baseSpace hE hi c) :
    UnitTorus.points _ hX ((f ≫ normalized hE hi c) ≫ toTorus hE hi c) = fun _ ↦ 1 := by
  rw [torus_values,normalized,bandGlobalPull_target]
  funext x
  change (bandGlobalPull f).onUnits ((project hE hi c).onUnits (parameterUnit hE hi c x)) = 1
  rw [parameter_project,map_one]

end Applications.Matroid.StrongFoundation
