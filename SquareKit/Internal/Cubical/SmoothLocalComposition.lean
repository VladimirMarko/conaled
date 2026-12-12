import SquareKit.Internal.Cubical.SmoothPatchReading
import SquareKit.Internal.Cubical.SmoothFilledUniverse

/-! Transport composition from the space of operations and inverse paths to local codes. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Mixed.PatchCode
open CategoryTheory Limits IndexedTree Decoding Realign
universe u

abbrev solution := PatchSpace.readPatch_surjective forget_square.{u} localPatch
def represent := solution.{u}.choose
theorem represent_over : represent.{u} ≫ PatchSpace.projection decoderMap = drop :=
  solution.choose_spec.choose

variable {W A : Ordinary.{u+1}} {π : A ⟶ W} {α : A ⟶ codeSpace}
    {σ : W ⟶ baseCodes} (e : IsPullback α π decoderMap σ)

theorem represent_read (z : choices σ) :
    PatchSpace.readPatch e (z := z.val ≫ represent)
      ((Category.assoc _ _ _).trans ((congrArg (z.val ≫ ·) represent_over).trans z.property)) =
        decode e z := by
  have k : PatchSpace.readPatch forget_square represent_over = localPatch :=
    solution.choose_spec.choose_spec
  exact (PatchSpace.readPatch_pre forget_square represent_over (square e z.property) e
    (forget_square.lift_fst _ _ _) z.property rfl _).symm.trans
      (congrArg (fun R : Patching (Projection.ofMap localMap) => R.pull (square e z.property)) k)

instance : IsIso represent.{u} := by
  apply isIso_of_yoneda_map_bijective
  intro T
  constructor
  · intro x y h
    change x ≫ represent = y ≫ represent at h
    have a : y ≫ drop = x ≫ drop := by
      rw [← represent_over, ← Category.assoc y, ← Category.assoc x, h]
    let q := IsPullback.of_hasPullback decoderMap (x ≫ drop)
    have b : (⟨x, rfl⟩ : choices (x ≫ drop)) = ⟨y, a⟩ := by
      apply (bijective q).1
      rw [← represent_read, ← represent_read]
      exact PatchSpace.readPatch_congr q _ _ h
    exact congrArg Subtype.val b
  · intro m
    let q := IsPullback.of_hasPullback decoderMap (m ≫ PatchSpace.projection decoderMap)
    obtain ⟨z, hz⟩ := (bijective q).2 (PatchSpace.readPatch q (z := m) rfl)
    exact ⟨z.val, PatchSpace.readPatch_injective q _ rfl ((represent_read q z).trans hz)⟩

theorem represent_square : IsPullback represent.{u} drop (PatchSpace.projection decoderMap)
    (𝟙 baseCodes) :=
  IsPullback.of_horiz_isIso ⟨represent_over.trans (Category.comp_id _).symm⟩

def composition : Composition drop.{u} :=
  Composition.pull (PatchSpace.lawful composition_lawful) represent_square

theorem lawful : composition.{u}.Lawful :=
  Composition.pull_lawful (PatchSpace.lawful Decoding.composition_lawful) represent_square

def localComposition : Composition (toUnit V.{u}) :=
  Composition.total composition universeComposition_lawful

theorem localComposition_lawful : localComposition.{u}.Lawful :=
  Composition.total_lawful lawful universeComposition_lawful

end SquareKit.Cubical.SmoothModes.Mixed.PatchCode
