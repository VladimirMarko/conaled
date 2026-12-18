import Applications.Geometry.LaurentPresentation
import Applications.Matroid.RescalingParameters
import Applications.Matroid.ShortRetract
import Applications.Matroid.UniversalComparison

/-! # Short generation preserves free unit parameters -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.Coefficients.LaurentBand.Presentation
universe u v
variable {I : Type v}
  {A X : Type u} [CommGroupWithZero A] [NullRelation A] [Band A]
  [CommGroupWithZero X] [NullRelation X] [Band X]
  (p : Presentation (.of A) I (.of X))

/-- The units do not change. Move short generation across Hom and apply
the original presentation to the enlarged target. -/
def short : Presentation (.of (ShortNull A)) I (.of (ShortNull X)) where
  base := ShortNull.map (A := A) (B := X) p.base
  unit := p.unit
  bijective B := by
    rcases subsingleton_or_nontrivial B with h|h
    · refine ⟨fun _ _ _ ↦ Hom.ext fun _ ↦ Subsingleton.elim _ _,?_⟩
      rintro ⟨f,t⟩
      let g := (p.split (.of A)).symm (Hom.id A,fun _ ↦ 1)
      exact ⟨f.comp (ShortNull.map (A := X) (B := A) g),Prod.ext (Hom.ext fun _ ↦ Subsingleton.elim _ _)
        (funext fun _ ↦ Units.ext (Subsingleton.elim _ _))⟩
    apply UnitIdyll.split_bijective
    let F := UnitIdyll B
    let e : Hom (ShortNull X) F ≃ Hom (ShortNull A) F × (I → Fˣ) :=
      (LongNull.transfer (F := F) (G := X)).trans ((p.split (.of (LongNull F))).trans
        (Equiv.prodCongr (LongNull.transfer (F := F) (G := A)).symm (Equiv.refl _)))
    exact e.bijective

section
variable {D Y Z : BandCat.{u}} (q : Presentation D I Y)
  (f : Hom Z Y) (g : Hom Y Z)

/-- Transport generators along a band isomorphism. -/
def transport (h : g.comp f = Hom.id Z) (k : f.comp g = Hom.id Y) :
    Presentation D I Z where
  base := g.comp q.base
  unit := g.onUnits ∘ q.unit
  bijective B := by
    let e : Hom Z B ≃ Hom Y B := {
      toFun a := a.comp g
      invFun a := a.comp f
      left_inv a := by dsimp only; rw [Hom.comp_assoc,h,Hom.comp_id]
      right_inv a := by dsimp only; rw [Hom.comp_assoc,k,Hom.comp_id] }
    exact (e.trans (q.split B)).bijective

end
end Applications.Matroid.Coefficients.LaurentBand.Presentation
