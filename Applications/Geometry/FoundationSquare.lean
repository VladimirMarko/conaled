import Applications.Geometry.LaurentComparison
import Applications.Geometry.FoundationProduct

/-! # Gluing a base map to prescribed unit values -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.Coefficients.LaurentBand.Presentation
open CategoryTheory BandScheme BandAffineMaps
universe u v
variable {A B X Y : BandCat.{u}} {I : Type v}
  (p : Presentation A I X) (q : Presentation B I Y) (b : Hom A B)

theorem split_extend {R : BandCat.{u}} (f : Hom Y R) :
    p.split R (f.comp (p.extend q b)) = ((q.split R f).1.comp b,(q.split R f).2) := by
  apply Prod.ext
  · change (f.comp (p.extend q b)).comp p.base = (f.comp q.base).comp b
    rw [Hom.comp_assoc,extend_base,Hom.comp_assoc]
  funext i
  change f.onUnits ((p.extend q b).onUnits (p.unit i)) = _
  rw [extend_unit]
  rfl

/-- The variables are prescribed by the first map. Only its restriction
to the base has to match the second map. -/
theorem amalgamate {R : BandCat.{u}} (f : Hom X R) (g : Hom B R)
    (h : f.comp p.base = g.comp b) :
    ∃! k : Hom Y R, k.comp (p.extend q b) = f ∧ k.comp q.base = g := by
  let k := (q.split R).symm (g,(p.split R f).2)
  have hk : q.split R k = (g,(p.split R f).2) := Equiv.apply_symm_apply _ _
  refine ⟨k,⟨(p.split R).injective ?_,congrArg Prod.fst hk⟩,?_⟩
  · rw [split_extend,hk]
    exact Prod.ext h.symm rfl
  rintro l ⟨hl,hg⟩
  apply (q.split R).injective
  rw [hk,← hl,split_extend]
  exact Prod.ext hg rfl

variable {Z : BandSpace.Space.{u}}

/-- The same universal property for maps from a locally affine space. -/
theorem lift_unique (hZ : BandSpace.LocallyAffine Z)
    (f : Z ⟶ affine X) (g : Z ⟶ affine B)
    (h : f ≫ specMap p.base = g ≫ specMap b) :
    ∃! k : Z ⟶ affine Y, k ≫ specMap (p.extend q b) = f ∧ k ≫ specMap q.base = g := by
  have he := congrArg bandGlobalPull h
  rw [bandGlobalPull_target,bandGlobalPull_target] at he
  obtain ⟨l,⟨hl,hr⟩,hu⟩ := p.amalgamate q b (R := Z.enrichment.obj ⊤)
    (bandGlobalPull f) (bandGlobalPull g) he
  refine ⟨ofGlobal hZ l,⟨band_hom_ext _ _ ?_,band_hom_ext _ _ ?_⟩,?_⟩
  · rw [bandGlobalPull_target,ofGlobal_globalPull,hl]
  · rw [bandGlobalPull_target,ofGlobal_globalPull,hr]
  rintro k ⟨hk,hg⟩
  apply band_hom_ext
  rw [ofGlobal_globalPull]
  apply hu
  rw [← bandGlobalPull_target,← bandGlobalPull_target,hk,hg]
  exact ⟨rfl,rfl⟩

end Applications.Matroid.Coefficients.LaurentBand.Presentation
