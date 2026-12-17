import Applications.Geometry.BandOpenImmersion

/-! # The open defined by finitely many band denominators -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open CategoryTheory AlgebraicGeometry PointedMonoidSpectrum
open Applications.Matroid.Coefficients
universe u v
namespace BandScheme
variable {B : Type u} [CommMonoidWithZero B] [NullRelation B] [Band B]
  {ι : Type v} (a : ι → B) (U : Finset ι)

namespace FiniteLocalization
open BandLocalization

abbrev generators := Submonoid.closure (a '' (U : Set ι))
abbrev powers := Submonoid.powers (∏ i ∈ U, a i)

omit [Band B] in
theorem invert_iff {C : Type*} [CommMonoidWithZero C] [NullRelation C] (f : Hom B C) :
    (∀ s : generators a U, IsUnit (f s)) ↔ ∀ s : powers a U, IsUnit (f s) := by
  let T := (IsUnit.submonoid C).comap f.toMonoidWithZeroHom.toMonoidHom
  change (∀ s : generators a U, s.val ∈ T) ↔ ∀ s : powers a U, s.val ∈ T
  have le (S : Submonoid B) : (∀ s : S, s.val ∈ T) ↔ S ≤ T :=
    ⟨fun h _ hx => h ⟨_,hx⟩,fun h s => h s.property⟩
  rw [le,le,Submonoid.powers_le,Submonoid.closure_le]
  change _ ↔ IsUnit (f (∏ i ∈ U, a i))
  rw [map_prod,IsUnit.prod_iff]
  exact Set.image_subset_iff

omit [Band B] in
private theorem inverted (S : Submonoid B) : ∀ s : S, IsUnit (unit S s) :=
  fun s => (Localization.monoidOf S).map_units s

def toPrincipal : Hom (Carrier (generators a U)) (Carrier (powers a U)) :=
  lift _ (unit _) ((invert_iff a U _).mpr (inverted _))

def fromPrincipal : Hom (Carrier (powers a U)) (Carrier (generators a U)) :=
  lift _ (unit _) ((invert_iff a U _).mp (inverted _))

def iso : BandCat.of (Carrier (generators a U)) ≅ BandCat.of (Carrier (powers a U)) where
  hom := toPrincipal a U
  inv := fromPrincipal a U
  hom_inv_id := by
    apply (homEquiv (generators a U)).injective
    apply Subtype.ext
    apply Hom.ext
    intro x
    change fromPrincipal a U (toPrincipal a U (of _ x)) = of _ x
    rw [toPrincipal,lift_of,fromPrincipal]
    exact lift_of _ _ _ x
  inv_hom_id := by
    apply (homEquiv (powers a U)).injective
    apply Subtype.ext
    apply Hom.ext
    intro x
    change toPrincipal a U (fromPrincipal a U (of _ x)) = of _ x
    rw [fromPrincipal,lift_of,toPrincipal]
    exact lift_of _ _ _ x

theorem factor : unit (generators a U) = (fromPrincipal a U).comp (unit (powers a U)) :=
  Hom.ext fun x => (lift_of _ _ _ x).symm

end FiniteLocalization

open FiniteLocalization

/-- The actual map on affine band schemes at a finite family of denominators. -/
def finiteLocalization :
    affine (BandLocalization.Carrier (generators a U)) ⟶ affine B :=
  specMap (BandLocalization.unit _)

instance finiteLocalization_open : BandSpace.IsOpenImmersion (finiteLocalization a U) := by
  rw [finiteLocalization,factor,specMap_comp]
  let e := spec.mapIso (iso a U).op
  have hi : BandSpace.IsOpenImmersion (specMap (fromPrincipal a U)) := by
    change SheafedSpace.IsOpenImmersion (BandSpace.toBand.map e.inv)
    infer_instance
  have hj := principal_isOpenImmersion B (∏ i ∈ U, a i)
  exact BandSpace.comp_open _ _

theorem finiteLocalization_range :
    Set.range (finiteLocalization a U).hom.hom.base = basicOpen (∏ i ∈ U, a i) := by
  rw [finiteLocalization,factor,specMap_comp]
  let e := spec.mapIso (iso a U).op
  have hs : Function.Surjective e.inv.hom.hom.base :=
    fun y => ⟨e.hom.hom.hom.base y,congrArg (fun f => f.hom.hom.base y) e.hom_inv_id⟩
  change Set.range ((PointedMonoidSheaf.affineMap (PointedMonoidLocalization.of
    (powers a U))).hom.base ∘ e.inv.hom.hom.base) = _
  exact (hs.range_comp _).trans (PointedMonoidScheme.principal_range _)

theorem mem_finiteLocalization_range (q : Prime B) :
    q ∈ Set.range (finiteLocalization a U).hom.hom.base ↔ ∀ i ∈ U, q ∈ basicOpen (a i) := by
  classical
  rw [finiteLocalization_range]
  change q ∈ basicOpen (∏ i ∈ U, a i) ↔ ∀ i ∈ U, q ∈ basicOpen (a i)
  induction U using Finset.induction_on with
  | empty => simp [basicOpen_one]
  | @insert i U hi ih => simp [Finset.prod_insert hi,basicOpen_mul,ih]

end BandScheme
