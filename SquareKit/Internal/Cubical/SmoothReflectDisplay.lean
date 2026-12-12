import SquareKit.Internal.Cubical.SmoothCompareTotal
import SquareKit.Internal.Cubical.SmoothLocalPatch

/-! Extend a small local display by classifying it before extension.
The resulting display is cartesian on the original parameter. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Mixed
open CategoryTheory Limits IndexedTree Decoding PatchCode
universe u
variable {Y X W : Ordinary.{u+1}} {q : Y ⟶ X} {i : X ⟶ W}
    (I : LocalLifting i) (h : SmallFibers.{u+1, u} q)
    (R : Patching (Projection.ofMap q)) {F : Composition q} (hF : F.Lawful)

structure Extension (i : X ⟶ W) (q : Y ⟶ X) where
  code : W ⟶ V
  total : Y ⟶ E
  square : IsPullback total q localMap (i ≫ code)

include I h R hF in
theorem extend_display :
    ∃ d : Extension i q, Composition.pull local_lawful d.square = F ∧
      localPatch.pull d.square = R := by
  let D := presentLocal q R h hF
  let c := (presentation.counitIso.app X).inv ≫ presentation.functor.map D.code
  obtain ⟨d, k, _⟩ := I.lift patching localComposition_lawful c (toUnit W) (by
    apply NatTrans.ext
    funext Z
    exact (Presheaf.terminal_unique _).trans (Presheaf.terminal_unique _).symm)
  let n := classifyLarge q h (forgetPatch ≫ underlying) D.code D.recovery
  have s : IsPullback n q localMap c := local_large q h R hF
  have t : IsPullback n q localMap (i ≫ d) := k.symm ▸ s
  refine ⟨⟨d, n, t⟩, ?_, ?_⟩
  · exact (comp_pull_eq t s local_lawful rfl k).trans (recover_local_large q h hF R)
  · exact (patch_pull_eq t s localPatch rfl k).trans (recover_patch_large q h hF R)

namespace Extension
variable (d : Extension i q)
abbrev space := pullback localMap d.code
abbrev display := pullback.snd localMap d.code
abbrev front := pullback.fst localMap d.code
abbrev decoded := IsPullback.of_hasPullback localMap d.code
abbrev unit := d.decoded.lift d.total (q ≫ i) (d.square.w.trans (Category.assoc _ _ _).symm)
theorem unit_square : IsPullback d.unit q d.display i := d.square.of_right' d.decoded
theorem small : SmallFibers.{u+1, u} d.display :=
  SmallFibers.pull (universal_small (forgetPatch ≫ underlying)) d.decoded
abbrev filled := Composition.pull_lawful local_lawful d.decoded
def patch := localPatch.pull d.decoded

theorem recover_comp :
    Composition.pull d.filled d.unit_square = Composition.pull local_lawful d.square :=
  (Composition.pull_paste local_lawful d.decoded d.unit_square).trans
    (comp_pull_eq _ _ local_lawful (d.decoded.lift_fst _ _ _) rfl)

theorem recover_patch : d.patch.pull d.unit_square = localPatch.pull d.square :=
  (localPatch.pull_paste d.decoded d.unit_square).trans
    (patch_pull_eq _ _ localPatch (d.decoded.lift_fst _ _ _) rfl)

include I in
theorem lifting : LocalLifting d.unit := I.base_change d.unit_square d.filled

end Extension

variable {p : X ⟶ W}
abbrev reflect_display (p : X ⟶ W) (h : SmallFibers.{u+1, u} q) (hF : F.Lawful) :=
  extend_display (LocalLifting.leaf p) (SmallFibers.trees h) (treePatching q)
    (Composition.onTrees_lawful _ hF)

namespace Extension
variable (d : Extension (includeLeaf p) (baseMap q))
abbrev both := includeLeaf q ≫ d.unit
theorem both_lifting : LocalLifting d.both :=
  LocalLifting.comp (LocalLifting.leaf q) (d.lifting (LocalLifting.leaf p))

theorem both_over : d.both ≫ d.display = q ≫ includeLeaf p := by
  rw [both, Category.assoc, d.unit_square.w, ← Category.assoc, leaf_over]

abbrev relabel (p : X ⟶ W) (q : Y ⟶ X) :=
  mapTrees (show q ≫ p = (q ≫ p) ≫ 𝟙 W from (Category.comp_id _).symm)

theorem forward_exists :
    ∃ f : trees (q ≫ p) ⟶ d.space, includeLeaf (q ≫ p) ≫ f = d.both ∧ f ≫ d.display = relabel p q :=
  LocalLifting.lift (LocalLifting.leaf (q ≫ p)) d.patch d.filled d.both _
    (d.both_over.trans (mapTrees_leaf _).symm)
end Extension
end SquareKit.Cubical.SmoothModes.Mixed
