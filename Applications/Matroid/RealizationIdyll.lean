import Applications.Matroid.RealizationBand
import Applications.Matroid.UnitIdyll

/-! # Descent of normalized realizations to the units and zero -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.PluckerBand.Realization
open Coefficients
variable {E B : Type*} {r : ℕ} {j : Fin r → E} {U : Set (Fin r → E)}
  [CommMonoidWithZero B] [NullRelation B] [Band B]

/-- Agreement on the ordered coordinates determines the entire band map,
including on the inverses of basis coordinates. -/
theorem hom_ext {f g : Hom (RealizationAlgebra j U) B}
    (h : ∀ i, f (coordinate j U i) = g (coordinate j U i)) : f = g :=
  (homEquiv j U).injective (Data.ext h)

namespace Data
variable (p : Data j U B)

theorem unit_or_zero (i : Fin r → E) : IsUnit (p.chart.val.val i) ∨ p.chart.val.val i = 0 :=
  (em (i ∈ U)).imp (p.val.property i) (p.property i)

variable [Nontrivial B]
local notation "ι" => UnitIdyll.inclusion B

private theorem strong_lift (q : (Fin r → E) → UnitIdyll B) (hq : Strong (ι ∘ q)) :
    Strong q := by
  cases r with
  | zero => trivial
  | succ n =>
    intro x y
    change IsNull (Finset.univ.val.map (terms q x y))
    rw [UnitIdyll.null_iff,Multiset.map_map,terms_map]
    exact hq x y

/-- Lift all coordinates together. Reflection of the signed sums uses
the full induced null relation, including relations longer than three. -/
def descend : Data j U (UnitIdyll B) := by
  let q := fun i ↦ UnitIdyll.lift _ (p.unit_or_zero i)
  have he (i) : ι (q i) = p.chart.val.val i := UnitIdyll.inclusion_lift _ _
  have eq : ι ∘ q = p.chart.val.val := funext he
  let a : Point (UnitIdyll B) E r :=
    { val := q
      repeated := by
        intro x i k h hx
        apply UnitIdyll.injective
        rw [he,p.chart.val.repeated x i k h hx,Hom.map_zero]
      swap := by
        intro x i k h
        apply UnitIdyll.injective
        rw [he,p.chart.val.swap x i k h,Hom.map_bandNegative,he]
      strong := strong_lift q (by rw [eq]; exact p.chart.val.strong) }
  refine ⟨⟨⟨a,?_⟩,?_⟩,?_⟩
  · apply UnitIdyll.injective
    change ι (q j) = ι 1
    rw [he,p.chart.property,Hom.map_one]
  · intro i hi
    apply isUnit_iff_ne_zero.mpr
    intro h
    exact (p.val.property i hi).ne_zero ((he i).symm.trans ((congrArg ι h).trans (ι).map_zero))
  · intro i hi
    apply UnitIdyll.injective
    change ι (q i) = ι 0
    rw [he,Hom.map_zero]
    exact p.property i hi

@[simp] theorem map_descend : p.descend.map ι = p :=
  Data.ext fun i ↦ UnitIdyll.inclusion_lift _ (p.unit_or_zero i)

@[simp] theorem descend_map (a : Data j U (UnitIdyll B)) : (a.map ι).descend = a := by
  have h := (a.map ι).map_descend
  apply Data.ext
  intro i
  apply UnitIdyll.injective
  exact congrArg (fun b ↦ b.chart.val.val i) h

end Data

local notation "A" => RealizationAlgebra j U
variable (j U)

/-- The universal tuple descends, and agreement on its coordinates
makes the inclusion a split epimorphism. -/
def sectionMap [Nontrivial A] : Hom A (UnitIdyll A) :=
  (homEquiv j U).symm (homEquiv j U (Hom.id A)).descend

theorem inclusion_sectionMap [Nontrivial A] :
    (UnitIdyll.inclusion A).comp (sectionMap j U) = Hom.id A := by
  apply (homEquiv j U).injective
  rw [homEquiv_natural,sectionMap,Equiv.apply_symm_apply,Data.map_descend]

theorem isUnit_or_eq_zero (a : A) : IsUnit a ∨ a = 0 := by
  cases subsingleton_or_nontrivial A with
  | inl h => exact .inr (Subsingleton.elim _ _)
  | inr h =>
    apply (UnitIdyll.range_iff a).mp
    exact ⟨sectionMap j U a,congrArg (fun f : Hom A A ↦ f a) (inclusion_sectionMap j U)⟩

/-- For arbitrary support the only obstruction to an idyll is collapse. -/
@[instance_reducible] def group [Nontrivial A] : CommGroupWithZero A :=
  commGroupWithZeroOfIsUnitOrEqZero (isUnit_or_eq_zero j U)

/-- A concrete generation statement. Clear a product of basis coordinates
to obtain a signed monomial in the ordered coordinates, possibly zero. -/
theorem signed_fraction (a : A) :
    ∃ d ∈ Submonoid.closure (coordinate j U '' U), IsUnit d ∧
      ∃ m, a * d = FreeBand.evaluate (coordinate j U) m := by
  let f := (projection j U).comp (BandLocalization.unit (denominators j U))
  let g := (NullIdeal.generated (chartRelations j)).projection
  have he : f.comp g = FreeBand.evaluate (coordinate j U) := by
    apply FreeBand.hom_ext
    intro i
    rw [FreeBand.evaluate_generator]
    rfl
  obtain ⟨x,rfl⟩ := (NullIdeal.generated (zeroRelations j U)).quotientMap_surjective a
  obtain ⟨⟨b,d⟩,h⟩ := (Localization.monoidOf (denominators j U)).surj x
  refine ⟨f d.val,?_,((Localization.monoidOf (denominators j U)).map_units d).map
    (projection j U).toMonoidWithZeroHom,?_⟩
  · refine Submonoid.closure_induction
      (motive := fun y _ ↦ f y ∈ Submonoid.closure (coordinate j U '' U)) ?_ ?_ ?_ d.property
    · rintro _ ⟨i,hi,rfl⟩
      exact Submonoid.subset_closure ⟨i,hi,rfl⟩
    · rw [Hom.map_one]
      exact Submonoid.one_mem _
    · intro a b _ _ ha hb
      rw [Hom.map_mul]
      exact Submonoid.mul_mem _ ha hb
  obtain ⟨m,rfl⟩ := (NullIdeal.generated (chartRelations j)).quotientMap_surjective b
  refine ⟨m,?_⟩
  rw [← he]
  change projection j U x * projection j U (BandLocalization.of _ d.val) = projection j U _
  rw [← Hom.map_mul]
  exact congrArg (projection j U) h

end Applications.Matroid.PluckerBand.Realization
