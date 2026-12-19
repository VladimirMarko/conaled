import SquareKit.Internal.Cubical.SmoothNamedCode
import SquareKit.Internal.Cubical.SmoothFlatPaste

/-! Classify displays on crisp contexts at one universal family.
Form Flat once there and compare the induced maps under substitution. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Types
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf Mixed Decoding Flat
universe u
abbrev codes := PatchCode.V.{u}.obj here
abbrev total := pullback localMap.{u} (Flat.eval PatchCode.V)
abbrev family := pullback.snd localMap.{u} (Flat.eval PatchCode.V)
abbrev square := IsPullback.of_hasPullback localMap.{u} (Flat.eval PatchCode.V)
abbrev operations := decoderOps.{u}.pull square

theorem small : SmallFibers.{u+1,u} family :=
  SmallFibers.pull (universal_small (forgetPatch ≫ underlying)) square

variable {K L J : Context.{u+1}} {A B C : Ordinary.{u+1}}
    {p : A ⟶ δ K} {q : B ⟶ δ L} {r : C ⟶ δ J}
    {P : LocalOperations p} (N : LocalCode P decoderOps.{u})

def classifying : A ⟶ total :=
  square.lift N.map (p ≫ delta (N.code.app here)) (by erw [Category.assoc, raw_eval, N.square.w])

theorem classified : IsPullback (classifying N) p family (delta (N.code.app here)) := by
  have c : IsPullback N.map p localMap (delta (N.code.app here) ≫ Flat.eval PatchCode.V) := by
    erw [raw_eval N.code]
    exact N.square
  exact c.of_right' square

variable {k : L ⟶ K} {m : B ⟶ A} (h : IsPullback m q p (delta k))

theorem classifying_pre : classifying (N.pre h) = m ≫ classifying N := by
  apply square.hom_ext
  · erw [classifying, IsPullback.lift_fst, Category.assoc, classifying, IsPullback.lift_fst]
    rfl
  · rw [(classified _).w, Category.assoc, (classified _).w, ← Category.assoc, h.w, Category.assoc]
    rfl

def flatName := classifyLocal (Flat.small small) (show LocalOperations (display family.{u})
  from ⟨_, filled operations.lawful, patch family⟩)

abbrev nextType := flatName.{u}.code.app here
abbrev nextMap := classifying flatName.{u}

variable {t : K ⟶ codes} {n : A ⟶ total} (u : IsPullback n p family (delta t))

def flatMap := change u ≫ nextMap

theorem flat_square : IsPullback (flatMap u) (display p) family (delta (t ≫ nextType)) :=
  composite (Flat.square u) (classified flatName)

theorem flat_pre : flatMap (composite h u) = change h ≫ flatMap u := by
  exact (congrArg (· ≫ nextMap) (change_comp h u)).trans (Category.assoc _ _ _)

theorem box_pre : box p ≫ flatMap u = raw.map n ≫ box family ≫ nextMap := by
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nextMap) (onMap_box u.w)).trans (Category.assoc _ _ _))

end SquareKit.Cubical.SmoothModes.Crisp.Types
