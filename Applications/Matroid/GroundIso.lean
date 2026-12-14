import Applications.Matroid.Simplification

/-! # Matroid isomorphisms on actual grounds -/

set_option autoImplicit false
set_option warningAsError true

open Set
namespace Applications.Matroid
variable {α β γ : Type*} {M : _root_.Matroid α} {N : _root_.Matroid β} {P : _root_.Matroid γ}

/-- Restrict the ambient type to the labelled ground. -/
abbrev onGround (M : _root_.Matroid α) := M.comap (Subtype.val : M.E → α)

/-- Outside labels play no role, even when the ambient types differ in size. -/
structure GroundIso (M : _root_.Matroid α) (N : _root_.Matroid β) where
  equiv : M.E ≃ N.E
  indep : ∀ X : Set M.E, N.Indep (Subtype.val '' (equiv '' X)) ↔ M.Indep (Subtype.val '' X)

namespace GroundIso

@[ext] theorem ext {f g : GroundIso M N} (h : ∀ x, f.equiv x = g.equiv x) : f = g := by
  cases f
  cases g
  congr
  exact Equiv.ext h

def refl (M : _root_.Matroid α) : GroundIso M M where
  equiv := Equiv.refl _
  indep := by simp

variable (f : GroundIso M N)

def symm : GroundIso N M where
  equiv := f.equiv.symm
  indep X := by simpa using (f.indep (f.equiv.symm '' X)).symm

def trans (g : GroundIso N P) : GroundIso M P where
  equiv := f.equiv.trans g.equiv
  indep X := by
    simpa only [Equiv.coe_trans, image_image, Function.comp_def] using
      (g.indep (f.equiv '' X)).trans (f.indep X)

theorem map_onGround : (onGround M).mapEquiv f.equiv = onGround N := by
  apply _root_.Matroid.ext_indep
  · ext x
    simp [onGround]
  · intro X _
    rw [← f.equiv.image_symm_image X, relabel_indep]
    simp only [onGround, _root_.Matroid.comap_indep_iff, Subtype.val_injective.injOn,
      and_true, f.indep]

theorem closure (X : Set M.E) :
    (onGround N).closure (f.equiv '' X) = f.equiv '' (onGround M).closure X := by
  rw [← f.map_onGround, relabel_closure]

theorem circuit (X : Set M.E) :
    (onGround N).IsCircuit (f.equiv '' X) ↔ (onGround M).IsCircuit X := by
  rw [← f.map_onGround, relabel_circuit]

theorem rank (X : Set M.E) :
    N.eRk (Subtype.val '' (f.equiv '' X)) = M.eRk (Subtype.val '' X) := by
  rw [← _root_.Matroid.eRk_comap, ← _root_.Matroid.eRk_comap M]
  exact (congrArg (fun A ↦ _root_.Matroid.eRk A (f.equiv '' X)) f.map_onGround.symm).trans
    (relabel_rank _ _ _)

open Flat

/-- Relabel a flat by taking the image of its ground labels. -/
def mapFlat (F : Flat M) : Flat N :=
  ofIsFlat N (Subtype.val '' (f.equiv '' (Subtype.val ⁻¹' carrier M F))) (by
    rw [_root_.Matroid.isFlat_iff_closure_eq]
    have h := f.closure (Subtype.val ⁻¹' carrier M F)
    simp only [onGround, _root_.Matroid.comap_closure_eq, image_preimage_eq_inter_range,
      Subtype.range_val, inter_eq_self_of_subset_left (carrier_subset M F),
      (carrier_isFlat M F).closure] at h
    have hh := congrArg (fun S : Set N.E ↦ Subtype.val '' S) h
    simpa only [image_preimage_eq_inter_range, Subtype.range_val,
      inter_eq_self_of_subset_left (N.closure_subset_ground _)] using hh)

theorem mem_mapFlat (F : Flat M) (x : M.E) :
    (f.equiv x).val ∈ carrier N (f.mapFlat F) ↔ x.val ∈ carrier M F := by
  rw [mapFlat, carrier_ofIsFlat, ← mem_preimage, preimage_image_eq _ Subtype.val_injective,
    ← mem_preimage, preimage_image_eq _ f.equiv.injective]
  rfl

theorem flat_le {F G : Flat M} :
    F ≤ G ↔ ∀ x : M.E, x.val ∈ carrier M F → x.val ∈ carrier M G :=
  ⟨fun h _ hx ↦ h hx, fun h x hx ↦ h ⟨x, carrier_subset M F hx⟩ hx⟩

theorem flat_ext {F G : Flat M}
    (h : ∀ x : M.E, x.val ∈ carrier M F ↔ x.val ∈ carrier M G) : F = G :=
  le_antisymm (flat_le.mpr fun x ↦ (h x).mp) (flat_le.mpr fun x ↦ (h x).mpr)

theorem symm_mapFlat (F : Flat M) : f.symm.mapFlat (f.mapFlat F) = F := by
  apply flat_ext
  intro x
  have h := f.symm.mem_mapFlat (f.mapFlat F) (f.equiv x)
  rw [show f.symm.equiv (f.equiv x) = x from f.equiv.symm_apply_apply x] at h
  exact h.trans (f.mem_mapFlat F x)

def flats : Flat M ≃o Flat N where
  toFun := f.mapFlat
  invFun := f.symm.mapFlat
  left_inv := f.symm_mapFlat
  right_inv := f.symm.symm_mapFlat
  map_rel_iff' := by
    intro F G
    change f.mapFlat F ≤ f.mapFlat G ↔ F ≤ G
    rw [flat_le, flat_le, f.equiv.surjective.forall]
    simp only [mem_mapFlat]

@[simp] theorem mem_flats (F : Flat M) (x : M.E) :
    (f.equiv x).val ∈ carrier N (f.flats F) ↔ x.val ∈ carrier M F := f.mem_mapFlat F x

@[simp] theorem flats_refl : (refl M).flats = OrderIso.refl _ := by
  apply OrderIso.ext
  funext F
  exact flat_ext (fun x ↦ (refl M).mem_flats F x)

theorem flats_trans (g : GroundIso N P) :
    (f.trans g).flats = f.flats.trans g.flats := by
  apply OrderIso.ext
  funext F
  apply flat_ext
  intro z
  obtain ⟨x, rfl⟩ := (f.trans g).equiv.surjective z
  exact ((f.trans g).mem_flats F x).trans
    ((g.mem_flats (f.flats F) (f.equiv x)).trans (f.mem_flats F x)).symm

theorem flats_point [IsSimple M] [IsSimple N] (x : M.E) :
    f.flats (point M x) = point N (f.equiv x) := by
  apply flat_ext
  intro y
  obtain ⟨z, rfl⟩ := f.equiv.surjective y
  rw [mem_flats, carrier_point, carrier_point, mem_singleton_iff, mem_singleton_iff,
    ← Subtype.ext_iff, ← Subtype.ext_iff, f.equiv.injective.eq_iff]

end GroundIso
end Applications.Matroid
