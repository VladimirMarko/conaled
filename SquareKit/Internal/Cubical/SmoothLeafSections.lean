import SquareKit.Internal.Cubical.SmoothSectionSpace
import SquareKit.Internal.Cubical.SmoothParameterExtension

/-! Restrict sections to leaves and extend the generic branch once.
The resulting extension is a map of presheaves in the slice. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.IndexedTree
open CategoryTheory Limits SectionSpace
universe u
variable {A W M : Ordinary.{u}} {π : A ⟶ W} {q : M ⟶ trees π}
abbrev branchSpace (π : A ⟶ W) (q : M ⟶ trees π) := space π (includeLeaf π) q
abbrev sectionSpace (π : A ⟶ W) (q : M ⟶ trees π) := space (baseMap π) (𝟙 _) q

def leafAt (π : A ⟶ W) (S : Over W) : pullback S.hom π ⟶ pullback S.hom (baseMap π) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ includeLeaf π)
    (by rw [Category.assoc, leaf_over, pullback.condition])

@[reassoc (attr := simp)] theorem leafAt_fst (π : A ⟶ W) (S : Over W) :
    leafAt π S ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _

@[reassoc (attr := simp)] theorem leafAt_snd (π : A ⟶ W) (S : Over W) :
    leafAt π S ≫ pullback.snd _ _ = pullback.snd _ _ ≫ includeLeaf π := pullback.lift_snd _ _ _

variable {S T : Over W}

theorem leafAt_pre (π : A ⟶ W) (g : T ⟶ S) :
    leafAt π T ≫ ((Over.pullback (baseMap π)).map g).left =
      ((Over.pullback π).map g).left ≫ leafAt π S := by
  apply pullback.hom_ext
  · simp [Over.pullback]
  · simp [Over.pullback]

def onLeaves (x : S ⟶ sectionSpace π q) : S ⟶ branchSpace π q :=
  (read _ _ _ _).symm ⟨leafAt π S ≫ (read _ _ _ _ x).val, by
    rw [Category.assoc, (read _ _ _ _ x).property, Category.comp_id, leafAt_snd]⟩

theorem read_onLeaves (x : S ⟶ sectionSpace π q) :
    (read _ _ _ _ (onLeaves x)).val = leafAt π S ≫ (read _ _ _ _ x).val :=
  congrArg Subtype.val ((read _ _ _ _).apply_symm_apply _)

theorem onLeaves_pre (x : S ⟶ sectionSpace π q) (g : T ⟶ S) :
    onLeaves (g ≫ x) = g ≫ onLeaves x := by
  apply (read _ _ _ _).injective
  apply Subtype.ext
  rw [read_onLeaves, read_pre, read_pre, read_onLeaves, ← Category.assoc, leafAt_pre, Category.assoc]

def restrictSections (π : A ⟶ W) (q : M ⟶ trees π) : sectionSpace π q ⟶ branchSpace π q :=
  onLeaves (𝟙 _)

theorem restrictSections_apply (x : S ⟶ sectionSpace π q) :
    x ≫ restrictSections π q = onLeaves x := by
  rw [restrictSections, ← onLeaves_pre, Category.comp_id]

variable (R : Patching (Projection.ofMap q)) {F : Composition q} (hF : F.Lawful)

include R hF in
theorem extend_at (x : S ⟶ branchSpace π q) :
    ∃ y : S ⟶ sectionSpace π q, onLeaves y = x := by
  let b := pullback.snd S.hom (baseMap π)
  let sq := IsPullback.of_hasPullback q b
  let f := (read _ _ _ _ x).val
  have e : f ≫ q = leafAt π S ≫ b := (read _ _ _ _ x).property.trans (leafAt_snd π S).symm
  let g := sq.lift f (leafAt π S) e
  obtain ⟨y,hy,h⟩ := parameter_section (IsPullback.of_hasPullback S.hom π).flip
    (IsPullback.of_hasPullback S.hom (baseMap π)).flip (leafAt_snd π S) (leafAt_fst π S)
    (R.pull sq) (Composition.pull_lawful hF sq) g (sq.lift_snd _ _ _)
  have p : (y ≫ pullback.fst q b) ≫ q = b ≫ 𝟙 _ := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, h, Category.id_comp, Category.comp_id]
  refine ⟨(read _ _ _ _).symm ⟨_,p⟩, ?_⟩
  apply (read _ _ _ _).injective
  apply Subtype.ext
  rw [read_onLeaves, Equiv.apply_symm_apply]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst q b) hy).trans
    (sq.lift_fst _ _ _))

def extendSections (R : Patching (Projection.ofMap q)) {F : Composition q} (hF : F.Lawful) :
    branchSpace π q ⟶ sectionSpace π q :=
  (extend_at R hF (𝟙 _)).choose

theorem extendSections_restrictSections :
    extendSections R hF ≫ restrictSections π q = 𝟙 _ :=
  (restrictSections_apply _).trans (extend_at R hF (𝟙 _)).choose_spec

end SquareKit.Cubical.SmoothModes.IndexedTree
