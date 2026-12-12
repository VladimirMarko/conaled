import SquareKit.Internal.Cubical.SmoothPatchConnection
import Examples.SmoothDecoder

/-! Test the representation on the raised tree family, including an
inverse path over the empty cover, and over the generic parameter. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace Examples.SmoothLocalComposition
open CategoryTheory Limits SquareKit SquareKit.Cubical SquareKit.Cubical.SmoothModes
open IndexedTree Mixed Decoding PatchCode SmoothMixedCodes SmoothIndexedTree

abbrev filledSquare := decoding_square.paste_horiz forget_square
abbrev flagsChoice : choices (treeCode ≫ drop) := ⟨treeCode, rfl⟩

theorem tree_read :
    PatchSpace.readPatch filledSquare (z := treeCode ≫ represent)
      ((Category.assoc _ _ _).trans (congrArg (treeCode ≫ ·) represent_over)) =
        localPatch.pull decoding_square :=
  (represent_read filledSquare flagsChoice).trans (read_eq _ _ decoding_square rfl)

theorem empty_inverse (b : Bool) (r : Chain.Weight one) :
    ((PatchSpace.readPatch filledSquare (z := treeCode ≫ represent)
      ((Category.assoc _ _ _).trans (congrArg (treeCode ≫ ·) represent_over))).inverse
      (X := zero) (I := one) ⊥ (SmoothOpenSite.finite_topology_le _ SmoothGeometricSite.empty_cover)
      ⟨emptyPatch b⟩ r).down =
    (treePatching (𝟙 flags)).inverse (X := zero) (I := one) ⊥
      (SmoothOpenSite.finite_topology_le _ SmoothGeometricSite.empty_cover) (emptyPatch b) r := by
  rw [tree_read]
  exact SmoothDecoder.empty_inverse b r

theorem distinguish {W : Ordinary.{1}} (x y : W ⟶ V)
    (h : x ≫ drop = y ≫ drop) (n : x ≠ y) :
    PatchCode.read (IsPullback.of_hasPullback decoderMap (y ≫ drop)) h ≠
      PatchCode.read (IsPullback.of_hasPullback decoderMap (y ≫ drop)) rfl (l := y) := by
  intro a
  have b : (⟨x, h⟩ : choices (y ≫ drop)) = ⟨y, rfl⟩ :=
    (bijective (IsPullback.of_hasPullback decoderMap (y ≫ drop))).1 a
  exact n (congrArg Subtype.val b)

theorem inverse_at_exit (R S : Patching (Projection.ofMap (raise.{0, 1}.map family)))
    (b : Bool) (r : Chain.Weight one) :
    ((PatchLine.exitLeg R S).atEnd true).inverse (X := zero) (I := one) ⊥
      (SmoothOpenSite.finite_topology_le _ SmoothGeometricSite.empty_cover) ⟨emptyPatch b⟩ r =
    R.inverse (X := zero) (I := one) ⊥
      (SmoothOpenSite.finite_topology_le _ SmoothGeometricSite.empty_cover) ⟨emptyPatch b⟩ r := by
  rw [PatchLine.exit_end]

theorem lift_tree {y : raise.{0, 1}.obj flags ⟶ V}
    (L : Line (raise.{0, 1}.obj flags) baseCodes)
    (s : treeCode ≫ drop = L.atEnd false) (t : y ≫ drop = L.atEnd true) :
    ∃ K : Line (raise.{0, 1}.obj flags) V,
      K.Above drop L ∧ K.atEnd false = treeCode ∧ K.atEnd true = y :=
  lift_line L s t

end Examples.SmoothLocalComposition
