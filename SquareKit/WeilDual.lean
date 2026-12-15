import SquareKit.WeilRestriction
import SquareKit.SmoothGeometricDual

/-! Comparing thickening by the real dual numbers with the dual presentation. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.WeilTensor
open CategoryTheory SmoothAlgebra SmoothPresentationSite EuclideanOpen FormalOpen
open SmoothGeometricKL SmoothOpenSite
attribute [local instance] DualExtension.smoothStructure

variable (A : Code) (b : Nilpotent.Augmentation (DualNumber ℝ))
  (p : FormalOpen.Coordinates (DualNumber ℝ))

def generator : Carrier p.presentation := p.equiv.symm DualNumber.eps

private theorem generator_sq : generator p * generator p = 0 := by
  rw [generator,← map_mul,DualNumber.eps_mul_eps,map_zero]

private def dualFactor : Hom (Carrier p.presentation) (Carrier (dual A)) :=
  (DualExtension.realHomEquiv.symm (eps A)).comp
    ((transfer b p.equiv).toSmooth p.equiv.toAlgHom)

private theorem right_generator : dualFactor A b p (generator p) = (eps A).val := by
  change DualExtension.lift DualExtension.realHom (eps A).val (eps A).property
    (p.equiv (p.equiv.symm DualNumber.eps)) = _
  rw [AlgEquiv.apply_symm_apply,DualExtension.lift_eps]

include b in
private theorem generator_ext {C : Code} (l r : Hom (Carrier p.presentation) (Carrier C))
    (h : l (generator p) = r (generator p)) : l = r := by
  let i := b.toSmooth p.equiv.symm.toAlgHom
  have e : l.comp i = r.comp i := by
    apply DualExtension.realHomEquiv.injective
    exact Subtype.ext h
  apply Hom.ext
  intro x
  have z := congrArg (fun k : Hom (DualNumber ℝ) (Carrier C) => k (p.equiv x)) e
  change l (p.equiv.symm (p.equiv x)) = r (p.equiv.symm (p.equiv x)) at z
  rwa [AlgEquiv.symm_apply_apply] at z

private def toDual : SumCode.sum A p.presentation ⟶ dual A :=
  SumCode.copair (smoothMap (inl A)) (dualFactor A b p)

private def newEps : {x : Carrier (SumCode.sum A p.presentation) // x*x=0} :=
  ⟨SumCode.inr A _ (generator p),by
    change (SumCode.inr A p.presentation).toAlgHom (generator p) * (SumCode.inr A p.presentation).toAlgHom (generator p) = 0
    rw [← map_mul,generator_sq,map_zero]⟩

private def fromDual : dual A ⟶ SumCode.sum A p.presentation :=
  dualLift _ _ (SumCode.inl A _) (newEps A p)

private theorem to_left : SumCode.inl A p.presentation ≫ toDual A b p = inl A :=
  SumCode.copair_left (smoothMap (inl A)) (dualFactor A b p)

private theorem to_right : SumCode.inr A p.presentation ≫ toDual A b p = dualFactor A b p :=
  SumCode.copair_right (smoothMap (inl A)) (dualFactor A b p)

private theorem from_left : inl A ≫ fromDual A p = SumCode.inl A p.presentation :=
  dualLift_inl _ _ _ _

private theorem from_right :
    (show p.presentation ⟶ dual A from dualFactor A b p) ≫ fromDual A p =
      SumCode.inr A p.presentation := by
  apply generator_ext b p (C := SumCode.sum A p.presentation)
  change smoothMap (fromDual A p) (dualFactor A b p (generator p)) = _
  rw [right_generator]
  exact dualLift_eps _ _ _ _

def dualIso : SumCode.sum A p.presentation ≅ dual A where
  hom := toDual A b p
  inv := fromDual A p
  hom_inv_id := by
    have hl : (show A ⟶ SumCode.sum A p.presentation from SumCode.inl A _) ≫
        (toDual A b p ≫ fromDual A p) = SumCode.inl A _ := by
      rw [← Category.assoc,to_left,from_left]
    have hr : (show p.presentation ⟶ SumCode.sum A p.presentation from SumCode.inr A _) ≫
        (toDual A b p ≫ fromDual A p) = SumCode.inr A _ := by
      rw [← Category.assoc,to_right,from_right]
    exact (SumCode.unique (SumCode.inl A p.presentation) (SumCode.inr A p.presentation)
      (smoothMap (toDual A b p ≫ fromDual A p)) hl hr).trans
      (SumCode.unique _ _ (smoothMap (𝟙 (SumCode.sum A p.presentation))) rfl rfl).symm
  inv_hom_id := by
    apply dual_ext
    · rw [← Category.assoc,from_left,to_left,Category.comp_id]
    · have h := dualLift_eps A _ (SumCode.inl A p.presentation) (newEps A p)
      change smoothMap (toDual A b p) (smoothMap (dualLift _ _ _ (newEps A p)) (eps A).val) =
        (eps A).val
      rw [h]
      exact (congrArg (fun k : p.presentation ⟶ dual A => smoothMap k (generator p))
        (to_right A b p)).trans (right_generator A b p)

def dualComparison (U : Domain) :
    dualChart U ≅ thickening U p.presentation (transfer b p.equiv) where
  hom := InducedCategory.homMk (dualIso (code U) b p).hom.op
  inv := InducedCategory.homMk (dualIso (code U) b p).inv.op
  hom_inv_id := by
    apply InducedCategory.homEquiv.injective
    exact congrArg Quiver.Hom.op (dualIso (code U) b p).inv_hom_id
  inv_hom_id := by
    apply InducedCategory.homEquiv.injective
    exact congrArg Quiver.Hom.op (dualIso (code U) b p).hom_inv_id

theorem dual_base (U : Domain) : (dualComparison b p U).hom ≫
    base (transfer b p.equiv) U = projection (dualChart U) := by
  apply InducedCategory.homEquiv.injective
  exact congrArg Quiver.Hom.op (to_left (code U) b p)

theorem dual_generator (U : Domain) :
    smoothMap (underlying.map (dualComparison b p U).hom).unop
      (SumCode.inr (code U) _ (generator p)) = (eps (code U)).val :=
  (congrArg (fun k : p.presentation ⟶ dual (code U) => smoothMap k (generator p))
    (to_right (code U) b p)).trans (right_generator (code U) b p)

end SquareKit.WeilTensor
