import Applications.Matroid.Geometric

/-! # Simplification by nonloop parallel classes -/

set_option autoImplicit false
set_option warningAsError true

open Set
namespace Applications.Matroid.Flat
variable {α : Type*} (M : _root_.Matroid α)

theorem parallelClass_eq_iff (x y : {x // M.IsNonloop x}) :
    parallelClass M x = parallelClass M y ↔ x.val ∈ M.closure {y.val} := by
  rw [Subtype.ext_iff, ← (parallelClass M y).property.le_iff_eq
    (parallelClass M x).property.ne_bot, parallelClass_le_iff]
  rfl

theorem classes_carrier (F : Flat M) :
    classes M (carrier M F) = Geometric.below _ F := by
  ext p
  obtain ⟨x, rfl⟩ := parallelClass_surjective M p
  constructor
  · rintro ⟨y, hy, h⟩
    rw [← h]
    exact (parallelClass_le_iff M y F).mpr hy
  · intro h
    exact ⟨x, (parallelClass_le_iff M x F).mp h, rfl⟩

theorem parallelClass_simple [IsSimple M] (x : {x // M.IsNonloop x}) :
    parallelClass M x = groundEquivAtoms M ⟨x.val, x.property.mem_ground⟩ :=
  Subtype.ext (ext M (IsSimple.closure_singleton _ x.property.mem_ground))

variable [M.Finite]

/-- Use the rank-one flats themselves as labels. -/
noncomputable abbrev simplify := Geometric.matroid (Flat M)

noncomputable def simplifyFlats : Flat M ≃o Flat (simplify M) :=
  Geometric.flatsIso _

theorem simplifyFlats_carrier (F : Flat M) :
    carrier _ (simplifyFlats M F) = classes M (carrier M F) :=
  (classes_carrier M F).symm

theorem simplifyFlats_symm_carrier (G : Flat (simplify M)) :
    carrier M ((simplifyFlats M).symm G) =
      M.loops ∪ Subtype.val '' (parallelClass M ⁻¹' carrier _ G) := by
  obtain ⟨F, rfl⟩ := (simplifyFlats M).surjective G
  rw [OrderIso.symm_apply_apply]
  ext x
  constructor
  · intro hx
    by_cases h : M.IsLoop x
    · exact Or.inl h
    let e : {x // M.IsNonloop x} := ⟨x, h, carrier_subset M F hx⟩
    exact Or.inr ⟨e, (parallelClass_le_iff M e F).mpr hx, rfl⟩
  · rintro (h | ⟨e, he, rfl⟩)
    · exact (show (⊥ : Flat M) ≤ F from bot_le) (by change x ∈ carrier M ⊥; rw [carrier_bot]; exact h)
    · exact (parallelClass_le_iff M e F).mp he

theorem simplify_closure (X : Set α) :
    (simplify M).closure (classes M X) = classes M (M.closure X) := by
  rw [Geometric.closure_eq, join_classes]
  exact (classes_carrier M (span M X)).symm

theorem mem_simplify_closure (x : {x // M.IsNonloop x}) (X : Set α) :
    parallelClass M x ∈ (simplify M).closure (classes M X) ↔ x.val ∈ M.closure X := by
  rw [Geometric.closure_eq, join_classes]
  exact parallelClass_le_iff M x _

theorem simplify_idempotent : simplify (simplify M) =
    ((simplify M).comap Subtype.val).mapEquiv (groundEquivAtoms (simplify M)) :=
  reconstruct _

/-- Pulling the simplified matroid back along the quotient restores every nonloop
label, including all parallel copies. -/
theorem comap_parallelClass :
    (simplify M).comap (parallelClass M) =
      M.comap (Subtype.val : {x // M.IsNonloop x} → α) := by
  apply _root_.Matroid.ext_closure
  intro X
  rw [_root_.Matroid.comap_closure_eq, _root_.Matroid.comap_closure_eq]
  have h : parallelClass M '' X = classes M (Subtype.val '' X) := by
    unfold classes
    congr 1
    exact (preimage_image_eq _ Subtype.val_injective).symm
  rw [h]
  ext e
  exact mem_simplify_closure M e _

theorem simplify_rank (X : Set α) :
    (simplify M).eRk (classes M X) = M.eRk X := by
  let Y : Set {x // M.IsNonloop x} := {e | e.val ∈ X}
  have h : Subtype.val '' Y = (X ∩ M.E) \ M.loops := by
    ext x
    constructor
    · rintro ⟨e, he, rfl⟩
      exact ⟨⟨he, e.property.mem_ground⟩, e.property.not_isLoop⟩
    · rintro ⟨⟨hx, hg⟩, hn⟩
      exact ⟨⟨x, hn, hg⟩, hx, rfl⟩
  change (simplify M).eRk (parallelClass M '' Y) = _
  rw [← _root_.Matroid.eRk_comap, comap_parallelClass, _root_.Matroid.eRk_comap, h,
    ← M.eRk_closure_eq, M.closure_sdiff_loops_eq, M.closure_inter_ground, M.eRk_closure_eq]

end Applications.Matroid.Flat

namespace Applications.Matroid.Geometric
variable {L K : Type*} [CompleteLattice L] [CompleteLattice K] (f : L ≃o K)

/-- Restrict a lattice isomorphism to its atoms. -/
def atomEquiv : Atom L ≃ Atom K where
  toFun p := ⟨f p.val, (f.isAtom_iff _).mpr p.property⟩
  invFun p := ⟨f.symm p.val, (f.symm.isAtom_iff _).mpr p.property⟩
  left_inv _ := Subtype.ext (f.symm_apply_apply _)
  right_inv _ := Subtype.ext (f.apply_symm_apply _)

theorem join_atomEquiv (X : Set (Atom L)) :
    joinAtoms K (atomEquiv f '' X) = f (joinAtoms L X) := by
  rw [joinAtoms, joinAtoms, f.map_sSup, ← sSup_image, image_image, image_image]
  rfl

theorem matroid_atomEquiv [Finite L] [IsAtomistic L] [IsUpperModularLattice L]
    [Finite K] [IsAtomistic K] [IsUpperModularLattice K] :
    (matroid L).mapEquiv (atomEquiv f) = matroid K := by
  apply _root_.Matroid.ext_closure
  intro Y
  rw [← (atomEquiv f).image_symm_image Y]
  rw [relabel_closure, closure_eq, closure_eq, join_atomEquiv]
  ext p
  obtain ⟨q, rfl⟩ := (atomEquiv f).surjective p
  rw [← mem_preimage, preimage_image_eq _ (atomEquiv f).injective]
  exact f.le_iff_le.symm

end Applications.Matroid.Geometric

namespace Applications.Matroid.Flat
variable {α β : Type*} (M : _root_.Matroid α) (f : α ≃ β)

/-- Transport labelled flats along an ambient equivalence. -/
def relabel : Flat M ≃o Flat (M.mapEquiv f) where
  toFun F := ofIsFlat _ (f '' carrier M F) (by
    rw [_root_.Matroid.isFlat_iff_closure_eq, relabel_closure, (carrier_isFlat M F).closure])
  invFun G := ofIsFlat _ (f.symm '' carrier _ G) (by
    rw [_root_.Matroid.isFlat_iff_closure_eq]
    apply f.injective.image_injective
    rw [← relabel_closure, Equiv.image_symm_image, (carrier_isFlat _ G).closure])
  left_inv F := ext _ (f.symm_image_image _)
  right_inv G := ext _ (f.image_symm_image _)
  map_rel_iff' := by
    intro F G
    exact image_subset_image_iff f.injective

theorem relabel_classes (X : Set α) :
    Geometric.atomEquiv (relabel M f) '' classes M X = classes (M.mapEquiv f) (f '' X) := by
  ext p
  obtain ⟨q, rfl⟩ := (Geometric.atomEquiv (relabel M f)).surjective p
  rw [← mem_preimage, preimage_image_eq _ (Geometric.atomEquiv (relabel M f)).injective]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h : (M.mapEquiv f).IsNonloop (f x.val) := by
      constructor
      · change f x.val ∉ (M.mapEquiv f).closure ∅
        rw [← image_empty f, relabel_closure, ← mem_preimage, preimage_image_eq _ f.injective]
        exact x.property.not_isLoop
      · exact mem_image_of_mem _ x.property.mem_ground
    refine ⟨⟨_, h⟩, mem_image_of_mem _ hx, Subtype.ext (ext _ ?_)⟩
    change (M.mapEquiv f).closure {f x.val} = f '' M.closure {x.val}
    rw [← image_singleton, relabel_closure]
  · rintro ⟨y, ⟨x, hx, he⟩, hy⟩
    have h : M.IsNonloop x := by
      constructor
      · intro hl
        apply y.property.not_isLoop
        change y.val ∈ (M.mapEquiv f).closure ∅
        rw [← image_empty f, relabel_closure, ← he]
        exact mem_image_of_mem _ hl
      · have hg : y.val ∈ f '' M.E := y.property.mem_ground
        rwa [← he, ← mem_preimage, preimage_image_eq _ f.injective] at hg
    refine ⟨⟨_, h⟩, hx, (Geometric.atomEquiv (relabel M f)).injective ?_⟩
    rw [← hy]
    apply Subtype.ext
    apply ext
    change f '' M.closure {x} = (M.mapEquiv f).closure {y.val}
    rw [← he, ← image_singleton, relabel_closure]

theorem simplify_relabel [M.Finite] :
    (simplify M).mapEquiv (Geometric.atomEquiv (relabel M f)) = simplify (M.mapEquiv f) :=
  Geometric.matroid_atomEquiv _

end Applications.Matroid.Flat
