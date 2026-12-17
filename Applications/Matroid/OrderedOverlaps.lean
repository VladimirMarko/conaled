import Applications.Matroid.OrderedCharts
import Applications.Matroid.BandLocalization

/-! # Intersections of ordered Plücker charts

One set of denominators handles pairs, triples and higher intersections.
Changing the distinguished tuple preserves that set. Enlarging the set
restricts the domain. Geometric applications to principal opens use
finite sets of denominators.
-/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.PluckerBand
open Coefficients
universe u v w
variable {E : Type u} {B : Type v} [CommMonoidWithZero B] [NullRelation B] [Band B]
  {C : Type w} [CommMonoidWithZero C] [NullRelation C] [Band C] {r : ℕ}
  {j k l : Fin r → E} {U V : Set (Fin r → E)}

abbrev Patch (j : Fin r → E) (U : Set (Fin r → E)) (B : Type v)
    [CommMonoidWithZero B] [NullRelation B] [Band B] :=
  {q : Chart j B // ∀ i ∈ U, IsUnit (q.val.val i)}

namespace Patch

def map (f : Hom B C) (p : Patch j U B) : Patch j U C :=
  ⟨p.val.map f,fun i hi => (p.property i hi).map f.toMonoidWithZeroHom⟩

def change (p : Patch j U B) (hk : k ∈ U) : Patch k U B :=
  ⟨p.val.val.normalize k (p.property k hk),
    fun i hi => p.val.val.normalize_unit (p.property k hk) (p.property i hi)⟩

theorem change_apply (p : Patch j U B) (hk : k ∈ U) (i : Fin r → E) :
    (p.change hk).val.val.val i = UnitRatio.value (p.val.val.val i) (p.property k hk) :=
  p.val.val.normalize_apply _ _ _

theorem change_map (p : Patch j U B) (hk : k ∈ U) (f : Hom B C) :
    (p.change hk).map f = (p.map f).change hk :=
  Subtype.ext (p.val.val.normalize_map (p.property k hk) f)

theorem change_self (p : Patch j U B) (hj : j ∈ U) : p.change hj = p :=
  Subtype.ext (p.val.normalize_self _)

theorem change_change (p : Patch j U B) (hk : k ∈ U) (hl : l ∈ U) :
    (p.change hk).change hl = p.change hl :=
  Subtype.ext (p.val.val.normalize_twice (p.property k hk) (p.property l hl))

def equiv (hj : j ∈ U) (hk : k ∈ U) : Patch j U B ≃ Patch k U B where
  toFun p := p.change hk
  invFun p := p.change hj
  left_inv p := (p.change_change hk hj).trans (p.change_self hj)
  right_inv p := (p.change_change hj hk).trans (p.change_self hk)

def forget (p : Patch j V B) (h : U ⊆ V) : Patch j U B :=
  ⟨p.val,fun i hi => p.property i (h hi)⟩

end Patch

def denominators (j : Fin r → E) (U : Set (Fin r → E)) : Submonoid (ChartAlgebra j) :=
  Submonoid.closure (chartCoordinate j '' U)

abbrev PatchAlgebra (j : Fin r → E) (U : Set (Fin r → E)) :=
  BandLocalization.Carrier (denominators j U)

def patchCoordinate (j : Fin r → E) (U : Set (Fin r → E)) (i : Fin r → E) : PatchAlgebra j U :=
  BandLocalization.of _ (chartCoordinate j i)

omit [Band B] in
private theorem units_iff (f : Hom (ChartAlgebra j) B) :
    (∀ s : denominators j U, IsUnit (f s)) ↔ ∀ i ∈ U, IsUnit (f (chartCoordinate j i)) := by
  constructor
  · exact fun h i hi => h ⟨_,Submonoid.subset_closure ⟨i,hi,rfl⟩⟩
  intro h s
  refine Submonoid.closure_induction (motive := fun x _ => IsUnit (f x)) ?_ ?_ ?_ s.property
  · rintro _ ⟨i,hi,rfl⟩
    exact h i hi
  · rw [map_one]; exact isUnit_one
  · intro a b _ _ ha hb
    rw [map_mul]
    exact ha.mul hb

def patchHomEquiv (j : Fin r → E) (U : Set (Fin r → E)) :
    Hom (PatchAlgebra j U) B ≃ Patch j U B :=
  (BandLocalization.homEquiv _).trans
    { toFun := fun f => ⟨chartHomEquiv j f.val,(units_iff f.val).mp f.property⟩
      invFun := fun p => ⟨(chartHomEquiv j).symm p.val,
        (units_iff _).mpr (by simpa only [chartHomEquiv_symm_coordinate] using p.property)⟩
      left_inv := fun f => Subtype.ext ((chartHomEquiv j).symm_apply_apply f.val)
      right_inv := fun p => Subtype.ext ((chartHomEquiv j).apply_symm_apply p.val) }

@[simp] theorem patchHomEquiv_apply (f : Hom (PatchAlgebra j U) B) (i : Fin r → E) :
    (patchHomEquiv j U f).val.val.val i = f (patchCoordinate j U i) := rfl

@[simp] theorem patchHomEquiv_symm_coordinate (p : Patch j U B) (i : Fin r → E) :
    (patchHomEquiv j U).symm p (patchCoordinate j U i) = p.val.val.val i :=
  congrArg (fun q : Patch j U B => q.val.val.val i) ((patchHomEquiv j U).apply_symm_apply p)

theorem patchHomEquiv_natural (f : Hom (PatchAlgebra j U) B) (g : Hom B C) :
    patchHomEquiv j U (g.comp f) = (patchHomEquiv j U f).map g := rfl

/-- Pull back from the k-normalization to the j-normalization. -/
def transition (j : Fin r → E) (hk : k ∈ U) : Hom (PatchAlgebra k U) (PatchAlgebra j U) :=
  (patchHomEquiv k U).symm ((patchHomEquiv j U (Hom.id _)).change hk)

theorem transition_evaluation (hk : k ∈ U) (f : Hom (PatchAlgebra j U) B) :
    patchHomEquiv k U (f.comp (transition j hk)) = (patchHomEquiv j U f).change hk := by
  rw [patchHomEquiv_natural,transition,Equiv.apply_symm_apply,Patch.change_map]
  rfl

theorem transition_comp (j : Fin r → E) (hk : k ∈ U) (hl : l ∈ U) :
    (transition j hk).comp (transition k hl) = transition j hl := by
  apply (patchHomEquiv l U).injective
  rw [transition_evaluation,transition,transition,Equiv.apply_symm_apply,Equiv.apply_symm_apply,
    Patch.change_change]

theorem transition_self (hj : j ∈ U) : transition j hj = Hom.id (PatchAlgebra j U) := by
  apply (patchHomEquiv j U).injective
  rw [transition,Equiv.apply_symm_apply,Patch.change_self]

theorem transition_inverse (hj : j ∈ U) (hk : k ∈ U) :
    (transition j hk).comp (transition k hj) = Hom.id (PatchAlgebra j U) := by
  rw [transition_comp,transition_self]

def restrictPatch (j : Fin r → E) (h : U ⊆ V) : Hom (PatchAlgebra j U) (PatchAlgebra j V) :=
  (patchHomEquiv j U).symm ((patchHomEquiv j V (Hom.id _)).forget h)

theorem restrictPatch_evaluation (h : U ⊆ V) (f : Hom (PatchAlgebra j V) B) :
    patchHomEquiv j U (f.comp (restrictPatch j h)) = (patchHomEquiv j V f).forget h := by
  rw [patchHomEquiv_natural,restrictPatch,Equiv.apply_symm_apply]
  rfl

theorem transition_restriction (j : Fin r → E) (hk : k ∈ U) (h : U ⊆ V) :
    (restrictPatch j h).comp (transition j hk) =
      (transition j (h hk)).comp (restrictPatch k h) := by
  apply (patchHomEquiv k U).injective
  rw [transition_evaluation,restrictPatch_evaluation,restrictPatch,transition,
    Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rfl

theorem restrictPatch_comp {W : Set (Fin r → E)} (j : Fin r → E) (h : U ⊆ V) (g : V ⊆ W) :
    (restrictPatch j g).comp (restrictPatch j h) = restrictPatch j (h.trans g) := by
  apply (patchHomEquiv j U).injective
  rw [restrictPatch_evaluation,restrictPatch,restrictPatch,Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  rfl

theorem restrictPatch_unit (j : Fin r → E) (h : U ⊆ V) :
    (restrictPatch j h).comp (BandLocalization.unit (denominators j U)) =
      BandLocalization.unit (denominators j V) := by
  apply (chartHomEquiv j).injective
  apply Subtype.ext
  apply Point.ext
  intro i
  exact patchHomEquiv_symm_coordinate ((patchHomEquiv j V (Hom.id _)).forget h) i

/-- On a pair the only extra denominator is the other chart's pivot. -/
theorem pair_lift_iff (f : Hom (ChartAlgebra j) B) (k : Fin r → E) :
    (∃ g : Hom (PatchAlgebra j {j,k}) B,
      g.comp (BandLocalization.unit (denominators j {j,k})) = f) ↔
      IsUnit (f (chartCoordinate j k)) := by
  constructor
  · rintro ⟨g,rfl⟩
    exact (patchHomEquiv j {j,k} g).property k (by simp)
  intro hk
  have hu : ∀ s : denominators j {j,k}, IsUnit (f s) := by
    apply (units_iff f).mpr
    rintro i (rfl|h)
    · rw [chartCoordinate_self,map_one]; exact isUnit_one
    rw [Set.mem_singleton_iff.mp h]
    exact hk
  exact ⟨_,congrArg Subtype.val ((BandLocalization.homEquiv _).apply_symm_apply ⟨f,hu⟩)⟩

end Applications.Matroid.PluckerBand
