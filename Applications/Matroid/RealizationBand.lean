import Applications.Matroid.OrderedOverlaps

/-! # Normalized realizations with prescribed basis tuples -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.PluckerBand.Realization
open Coefficients
universe u v w
variable {E : Type u} {r : ℕ} {j k l : Fin r → E} {U : Set (Fin r → E)}
  {B : Type v} [CommMonoidWithZero B] [NullRelation B] [Band B]
  {C : Type w} [CommMonoidWithZero C] [NullRelation C] [Band C]

/-- Invert the prescribed coordinates and set every remaining coordinate to zero. -/
abbrev Data (j : Fin r → E) (U : Set (Fin r → E)) (B : Type v)
    [CommMonoidWithZero B] [NullRelation B] [Band B] :=
  {p : Patch j U B // ∀ i ∉ U, p.val.val.val i = 0}

namespace Data
def chart (p : Data j U B) : Chart j B := p.val.val

@[ext] theorem ext {p q : Data j U B} (h : ∀ i, p.chart.val.val i = q.chart.val.val i) : p = q :=
  Subtype.ext (Subtype.ext (Subtype.ext (Point.ext h)))

def map (f : Hom B C) (p : Data j U B) : Data j U C :=
  ⟨p.val.map f,fun i hi => (congrArg f (p.property i hi)).trans f.map_zero⟩

def change (p : Data j U B) (hk : k ∈ U) : Data k U B :=
  ⟨p.val.change hk,by
    intro i hi
    rw [Patch.change_apply,UnitRatio.value,p.property i hi,zero_mul]⟩

theorem change_map (p : Data j U B) (hk : k ∈ U) (f : Hom B C) :
    (p.change hk).map f = (p.map f).change hk :=
  Subtype.ext (p.val.change_map hk f)

theorem change_self (p : Data j U B) (hj : j ∈ U) : p.change hj = p :=
  Subtype.ext (p.val.change_self hj)

theorem change_change (p : Data j U B) (hk : k ∈ U) (hl : l ∈ U) :
    (p.change hk).change hl = p.change hl :=
  Subtype.ext (p.val.change_change hk hl)

end Data

def zeroRelations (j : Fin r → E) (U : Set (Fin r → E)) (s : Multiset (PatchAlgebra j U)) : Prop :=
  ∃ i ∉ U, s = patchCoordinate j U i ::ₘ 0

abbrev RealizationAlgebra (j : Fin r → E) (U : Set (Fin r → E)) :=
  (NullIdeal.generated (zeroRelations j U)).Quotient

def projection (j : Fin r → E) (U : Set (Fin r → E)) : Hom (PatchAlgebra j U) (RealizationAlgebra j U) :=
  (NullIdeal.generated (zeroRelations j U)).projection

def coordinate (j : Fin r → E) (U : Set (Fin r → E)) (i : Fin r → E) : RealizationAlgebra j U :=
  projection j U (patchCoordinate j U i)

private theorem zero_iff (f : Hom (PatchAlgebra j U) B) :
    (∀ s, zeroRelations j U s → IsNull (s.map f)) ↔
      ∀ i ∉ U, (patchHomEquiv j U f).val.val.val i = 0 := by
  constructor
  · intro h i hi
    simpa only [Multiset.map_cons,Multiset.map_zero,Band.null_singleton_iff,
      patchHomEquiv_apply] using h _ ⟨i,hi,rfl⟩
  rintro h _ ⟨i,hi,rfl⟩
  rw [Multiset.map_cons,Multiset.map_zero,Band.null_singleton_iff]
  exact h i hi

def homEquiv (j : Fin r → E) (U : Set (Fin r → E)) : Hom (RealizationAlgebra j U) B ≃ Data j U B :=
  (NullIdeal.homEquiv (zeroRelations j U)).trans
    ((patchHomEquiv j U).subtypeEquiv zero_iff)

theorem homEquiv_apply (f : Hom (RealizationAlgebra j U) B) (i : Fin r → E) :
    (homEquiv j U f).chart.val.val i = f (coordinate j U i) := rfl

theorem homEquiv_natural (f : Hom (RealizationAlgebra j U) B) (g : Hom B C) :
    homEquiv j U (g.comp f) = (homEquiv j U f).map g := rfl

/-- The chart changes on simultaneous localizations descend to the quotients. -/
def transition (j : Fin r → E) (hk : k ∈ U) : Hom (RealizationAlgebra k U) (RealizationAlgebra j U) :=
  (homEquiv k U).symm ((homEquiv j U (Hom.id _)).change hk)

theorem transition_evaluation (hk : k ∈ U) (f : Hom (RealizationAlgebra j U) B) :
    homEquiv k U (f.comp (transition j hk)) = (homEquiv j U f).change hk := by
  rw [homEquiv_natural,transition,Equiv.apply_symm_apply,Data.change_map]
  rfl

theorem projection_transition (j : Fin r → E) (hk : k ∈ U) :
    (projection j U).comp (PluckerBand.transition j hk) =
      (transition j hk).comp (projection k U) := by
  apply (patchHomEquiv k U).injective
  rw [PluckerBand.transition_evaluation]
  exact (congrArg Subtype.val (transition_evaluation hk (Hom.id (RealizationAlgebra j U)))).symm

theorem transition_comp (j : Fin r → E) (hk : k ∈ U) (hl : l ∈ U) :
    (transition j hk).comp (transition k hl) = transition j hl := by
  apply (homEquiv l U).injective
  rw [transition_evaluation,transition,transition,Equiv.apply_symm_apply,
    Equiv.apply_symm_apply,Data.change_change]

theorem transition_self (hj : j ∈ U) : transition j hj = Hom.id (RealizationAlgebra j U) := by
  rw [transition,Data.change_self,Equiv.symm_apply_apply]

end Applications.Matroid.PluckerBand.Realization
