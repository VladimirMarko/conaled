import SquareKit.Internal.Cubical.SmoothCodePath
import SquareKit.Internal.Cubical.SmoothUnitInputs
import SquareKit.Internal.Cubical.SmoothPatchSize
import SquareKit.Internal.Cubical.SmoothPatchConnection

/-! Classify the reflected family of coherent lifts. On a unit
datum its equivalence with the given family supplies the inverse. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Mixed.PatchCode
open CategoryTheory Limits IndexedTree Decoding
universe u

abbrev inputs := PatchInput.induced (toUnit V.{u}) localMap
abbrev reflected := baseMap inputs.{u}

theorem reflected_small : SmallFibers.{u+1, u} reflected.{u} :=
  SmallFibers.trees (SmallFibers.induced _ (universal_small (forgetPatch ≫ underlying)))

abbrev liftedLaw := PatchInput.compose_lawful (toUnit V.{u}) local_lawful
abbrev reflectedLaw := Composition.onTrees_lawful _ liftedLaw.{u}
abbrev family := presentLocal reflected.{u} (treePatching _) reflected_small reflectedLaw

def patchMap := (presentation.counitIso.app (PatchInput.all (toUnit V.{u}))).inv ≫
  presentation.functor.map family.code
abbrev totalMap := classifyLarge reflected.{u} reflected_small (forgetPatch ≫ underlying)
  family.code family.recovery

theorem patch_square : IsPullback totalMap.{u} reflected localMap patchMap :=
  local_large _ _ (treePatching _) reflectedLaw

abbrev units := PatchInput.unit_square (toUnit V.{u}) localMap
abbrev elements := (Covered.post_square localMap.{u}).flip

theorem patch_line :
    ∃ K : Line (Covered.all V.{u}) V, K.atEnd false = Covered.unitMap (toUnit V) ≫ patchMap ∧
      K.atEnd true = Covered.forget V := by
  have z := PatchInput.unitInverse localPatch.{u} local_lawful
  have f := Composition.pull_lawful local_lawful elements.{u}
  let v := z.reflect (localPatch.pull elements) f (PatchInput.retain_lawful local_lawful)
  have j := ((mapTrees_pullback units.{u}).paste_horiz patch_square).paste_horiz forget_square
  have q := elements.{u}.paste_horiz forget_square
  obtain ⟨L, h, k⟩ := code_path j q v
  obtain ⟨K, _, s, t⟩ := lift_line L h.symm k.symm
  exact ⟨K, s, t⟩

def patching : Patching (Projection.ofMap (toUnit V.{u})) :=
  Patching.ofMaps patchMap patch_line.choose (by
    apply NatTrans.ext
    funext X
    exact (Presheaf.terminal_unique _).trans (Presheaf.terminal_unique _).symm)
    (fun _ _ => Subsingleton.elim (α := PUnit) _ _)
    patch_line.choose_spec.1 patch_line.choose_spec.2

end SquareKit.Cubical.SmoothModes.Mixed.PatchCode
