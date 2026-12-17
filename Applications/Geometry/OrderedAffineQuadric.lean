import Applications.Geometry.OrderedAffinePoints
import Applications.Geometry.OrderedFamilyQuadric

/-! # Alternating extension on primitive classes agrees with the six-chart geometry -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory BandScalarSheaf BandLine
namespace Applications.Matroid.PluckerBand.Six
open Coefficients PluckerCharts.FieldChart
variable {B C : Type} [CommMonoidWithZero B] [NullRelation B] [Band B]
  [CommMonoidWithZero C] [NullRelation C] [Band C]

def extendPrimitive (q : PluckerBandFamilies.PrimitiveTuple B) : Primitive B (Fin 4) 2 :=
  ⟨extend ⟨q.val,q.property.2⟩,by
    obtain ⟨i,hi⟩ := q.property.1
    exact Or.inr ⟨pair i,by rw [extend_pair]; exact hi⟩⟩

theorem extendPrimitive_map (q : PluckerBandFamilies.PrimitiveTuple B) (f : Hom B C) :
    extendPrimitive (q.map f) = (extendPrimitive q).map f := by
  apply Subtype.ext
  apply quadricEquiv.injective
  apply Subtype.ext
  funext i
  change (extend _).val (pair i) = f ((extend _).val (pair i))
  rw [extend_pair,extend_pair]
  rfl

variable [Nontrivial B] (q : PluckerBandFamilies.PrimitiveTuple B)

private theorem read_extension :
    (family (PluckerBandFamilies.primitiveFamily B q)).inFrame B
      (regularFrame (affineSheaf B) ⊤) = extendPrimitive q := by
  apply Subtype.ext
  apply quadricEquiv.injective
  apply Subtype.ext
  funext i
  change ((family (PluckerBandFamilies.primitiveFamily B q)).inFrame B
    (regularFrame (affineSheaf B) ⊤)).val.val (pair i) =
      (extend ⟨q.val,q.property.2⟩).val (pair i)
  rw [Family.inFrame_apply,family_pair,extend_pair]
  exact read_constant (q.val i)

def extensionIso : (extendPrimitive q).family ≅ family (PluckerBandFamilies.primitiveFamily B q) := by
  rw [← read_extension]
  exact asIso (Family.inFrameHom B _ _)

def sixPointEquiv (B : Type) [CommMonoidWithZero B] [NullRelation B] [Band B] [Nontrivial B] :
    PluckerBandFamilies.PrimitiveClass B ≃ (BandScheme.affine B ⟶ PluckerCharts.geometry) :=
  (PluckerBandFamilies.affineClassificationEquiv B).trans
    (PluckerBandFamilies.classificationEquiv (affineBase B))

theorem extension_classifier :
    affinePointEquiv B (Fin 4) 2 (extendPrimitive q).toClass ≫ quadricGeometryIso.hom =
      sixPointEquiv B (Quotient.mk _ q) := by
  change (extendPrimitive q).family.classifier (S := affineBase B) ≫ _ = _
  rw [(extensionIso q).hom.classifier_eq (S := affineBase B)]
  exact classifier_pair (S := affineBase B) _

def primitiveEquiv (B : Type) [CommMonoidWithZero B] [NullRelation B] [Band B] [Nontrivial B] :
    PluckerBandFamilies.PrimitiveClass B ≃ PrimitiveClass B (Fin 4) 2 :=
  (sixPointEquiv B).trans ((Iso.homCongr (Iso.refl _) quadricGeometryIso.symm).trans
    (affinePointEquiv B (Fin 4) 2).symm)

theorem primitiveEquiv_apply :
    primitiveEquiv B (Quotient.mk _ q) = (extendPrimitive q).toClass := by
  apply (affinePointEquiv B (Fin 4) 2).injective
  rw [primitiveEquiv,Equiv.trans_apply,Equiv.trans_apply,Equiv.apply_symm_apply]
  change 𝟙 _ ≫ sixPointEquiv B _ ≫ quadricGeometryIso.inv = _
  rw [Category.id_comp,← extension_classifier,Category.assoc,quadricGeometryIso.hom_inv_id,
    Category.comp_id]

theorem primitiveEquiv_naturality [Nontrivial C] (f : Hom B C)
    (p : PluckerBandFamilies.PrimitiveClass B) :
    primitiveEquiv C (p.map f) = (primitiveEquiv B p).map f := by
  refine Quotient.inductionOn p ?_
  intro a
  change primitiveEquiv C (Quotient.mk _ (a.map f)) = _
  rw [primitiveEquiv_apply,primitiveEquiv_apply,extendPrimitive_map]
  rfl

end Applications.Matroid.PluckerBand.Six
