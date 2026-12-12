import SquareKit.Internal.Cubical.SmoothTreeRaise
import SquareKit.Internal.Cubical.SmoothPullbackPatch
import SquareKit.Internal.Cubical.SmoothPullbackComposition
import SquareKit.Internal.Cubical.SmoothLocalExtension

/-! Extend along the raised leaf map. Transport the motive by
pullback, keeping the supplied filling and patch operations. -/
set_option warningAsError true
noncomputable section
set_option autoImplicit false
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Opposite SmoothPresentationSite IndexedTree
universe u v
variable {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ}
variable {A W : Ordinary.{u}}

namespace IndexedTree
variable {π : A ⟶ W} {M : Ordinary.{max u v}} {r : M ⟶ raise.{u,v}.obj (trees π)}

theorem raised_square (r : M ⟶ raise.{u,v}.obj (trees π)) :
    IsPullback (𝟙 M) (r ≫ (treeIso π).hom) r (treeIso π).inv :=
  IsPullback.of_horiz_isIso ⟨by simp⟩

variable (H : Patching (Projection.ofMap r)) {F : Composition r} (hF : F.Lawful)
  (a : raise.{u,v}.obj A ⟶ M) (ha : a ≫ r = raise.map (includeLeaf π))

theorem raised_branch (ha : a ≫ r = raise.map (includeLeaf π)) :
    a ≫ r ≫ (treeIso π).hom = includeLeaf (raise.map π) := by
  rw [← Category.assoc, ha, treeIso_leaf]

def extendRaised (ha : a ≫ r = raise.map (includeLeaf π)) : raise.{u,v}.obj (trees π) ⟶ M :=
  (treeIso π).hom ≫ extendLocal (H.pull (raised_square r))
    (Composition.pull_lawful hF (raised_square r)) a (raised_branch a ha)

theorem extendRaised_leaf :
    raise.map (includeLeaf π) ≫ extendRaised H hF a ha = a := rfl

theorem extendRaised_section :
    extendRaised H hF a ha ≫ r = 𝟙 _ := by
  have e := extendLocal_section (H.pull (raised_square r))
    (Composition.pull_lawful hF (raised_square r)) a (raised_branch a ha)
  apply (cancel_mono (treeIso π).hom).mp
  unfold extendRaised
  rw [Category.assoc, Category.assoc, e, Category.comp_id, Category.id_comp]

open Limits

theorem lift_local {B : Ordinary.{max u v}} (π : A ⟶ W) (q : M ⟶ B)
    (R : Patching (Projection.ofMap q)) {G : Composition q} (hG : G.Lawful)
    (a : raise.{u,v}.obj A ⟶ M) (b : raise.{u,v}.obj (trees π) ⟶ B)
    (e : a ≫ q = raise.map (includeLeaf π) ≫ b) :
    ∃ d : raise.{u,v}.obj (trees π) ⟶ M, raise.map (includeLeaf π) ≫ d = a ∧ d ≫ q = b := by
  have sq := IsPullback.of_hasPullback q b
  let f := sq.lift a (raise.map (includeLeaf π)) e
  have hf : f ≫ pullback.snd q b = raise.map (includeLeaf π) := sq.lift_snd _ _ _
  let K := R.pull sq
  have hK := Composition.pull_lawful hG sq
  refine ⟨extendRaised K hK f hf ≫ pullback.fst q b, ?_, ?_⟩
  · rw [← Category.assoc, extendRaised_leaf]
    exact sq.lift_fst _ _ _
  · rw [Category.assoc, pullback.condition, ← Category.assoc, extendRaised_section, Category.id_comp]

end IndexedTree
end SquareKit.Cubical.SmoothModes
