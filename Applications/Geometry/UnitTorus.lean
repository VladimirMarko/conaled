import Applications.Geometry.LaurentPresentation
import Applications.Geometry.BandAffineMaps

/-! # The split torus representing families of global units -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.Coefficients.UnitTorus
open CategoryTheory BandAffineMaps BandScheme
universe u
variable (I : Type u) [Finite I]

/-- The free band on no generators in the same universe as the labels. -/
abbrev ground := BandCat.of (FreeBand.Carrier PEmpty.{u+1})

abbrev algebra := LaurentBand.tower ground.{u} (Nat.card I)
abbrev space := affine (algebra I)

variable {B : Type u} [CommMonoidWithZero B] [NullRelation B] [Band B]
  {C : Type u} [CommMonoidWithZero C] [NullRelation C] [Band C]

private def forgetGround : Hom ground.{u} B × (I → Bˣ) ≃ (I → Bˣ) where
  toFun := Prod.snd
  invFun t := (FreeBand.evaluate PEmpty.elim,t)
  left_inv _ := Prod.ext (FreeBand.hom_ext (fun i ↦ i.elim)) rfl
  right_inv _ := rfl

def homEquiv : Hom (algebra I) B ≃ (I → Bˣ) :=
  (LaurentBand.namedEquiv ground (Finite.equivFin I).symm).trans (forgetGround I)

theorem homEquiv_natural (f : Hom (algebra I) B) (g : Hom B C) :
    homEquiv I (g.comp f) = g.onUnits ∘ homEquiv I f := by
  unfold homEquiv
  rw [Equiv.trans_apply,LaurentBand.namedEquiv_natural]
  rfl

variable {X Y : BandSpace.Space.{u}}

/-- Maps into the torus give arbitrary global units for each label. -/
def points (hX : BandSpace.LocallyAffine X) :
    (X ⟶ space I) ≃ (I → (X.enrichment.obj ⊤)ˣ) :=
  (affineTargetEquiv hX).trans (homEquiv I)

theorem points_pullback (hX : BandSpace.LocallyAffine X) (hY : BandSpace.LocallyAffine Y)
    (f : X ⟶ Y) (g : Y ⟶ space I) :
    points I hX (f ≫ g) = (f.toMap.app ⊤).onUnits ∘ points I hY g := by
  change homEquiv I (bandGlobalPull (f ≫ g)) = _
  rw [bandGlobalPull_comp]
  exact homEquiv_natural I (bandGlobalPull g) (f.toMap.app ⊤)

end Applications.Matroid.Coefficients.UnitTorus
