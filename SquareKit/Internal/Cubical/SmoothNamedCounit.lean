import SquareKit.Internal.Cubical.SmoothFoldPull
import SquareKit.Internal.Cubical.SmoothCompositionalFlat
import SquareKit.Internal.Cubical.SmoothCohereChange
import SquareKit.Internal.Cubical.SmoothModePull

/-! Counit substitution for local operations recovered from a type name.
The argument of Flat need not be a leaf. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf Mixed Decoding Flat
universe u

namespace Flat
variable {K L : Context.{u}} {A B : Ordinary.{u}} {p : A ⟶ δ K} {q : B ⟶ δ L}
    {s : K ⟶ L} {m : A ⟶ B} (h : IsPullback m p q (delta s)) (Q : LocalOperations q)

theorem exit_pull : exit (Q.pull h) ≫ m = change h ≫ exit Q :=
  fold_pull Q h (eval_over p) (eval_over q) (raw_square h).w
    (constantMode.adjunction.counit.naturality m).symm

theorem Evaluation.fromOps_pull :
    fromOps (Q.pull h) = (fromOps Q).pull h := by
  have r : exit (Q.pull h) = ((fromOps Q).pull h).read :=
    h.hom_ext ((exit_pull h Q).trans ((fromOps Q).pull_read h).symm)
      ((exit_over _).trans ((fromOps Q).pull h).over.symm)
  unfold fromOps
  congr 1
end Flat

namespace Crisp.Types
variable {K : Context.{u+1}} {A X : Ordinary.{u+1}} {p : A ⟶ δ K}
    {P : LocalOperations p} (N : LocalCode P decoderOps.{u})

theorem classified_operations : operations.pull (classified N) = P := by
  have m : classifying N ≫ pullback.fst _ _ = N.map := square.lift_fst _ _ _
  apply LocalOperations.ext
  · exact (Composition.pull_paste decoderOps.lawful square (classified N)).trans
      ((comp_pull_eq _ _ decoderOps.lawful m (raw_eval N.code)).trans N.recover)
  · exact (decoderOps.patch.pull_paste square (classified N)).trans
      ((patch_pull_eq _ _ decoderOps.patch m (raw_eval N.code)).trans N.patches)

theorem classified_exit :
    exit P ≫ classifying N = change (classified N) ≫ exit operations := by
  have e := exit_pull (classified N) operations
  rw [classified_operations] at e
  exact e

def flatValue {v : X ⟶ δ K} (x : X ⟶ space p) (hx : x ≫ display p = v) :
    FlatCodes.Value flatCodes.{u} ((v ≫ delta (N.code.app here)) ≫ flatCodes.step) :=
  ⟨x ≫ flatMap (classified N), by
    erw [Category.assoc, (flat_square (classified N)).w, ← Category.assoc, hx, Category.assoc]
    rfl⟩

theorem compositional_counit {v : X ⟶ δ K} (x : X ⟶ space p) (hx : x ≫ display p = v) :
    (flatValue N x hx).counit.val = (x ≫ exit P) ≫ classifying N := by
  have r : (flatValue N x hx).read = x ≫ change (classified N) := by
    apply flatCodes.square.hom_ext
    · exact (flatValue N x hx).read_map.trans (Category.assoc _ _ _).symm
    · refine (flatValue N x hx).read_over.trans ?_
      erw [Category.assoc, (Flat.square (classified N)).w, ← Category.assoc, hx]
      rfl
  change (flatValue N x hx).read ≫ exit operations = _
  rw [r]
  exact (Category.assoc _ _ _).trans ((congrArg (x ≫ ·) (classified_exit N).symm).trans
    (Category.assoc _ _ _).symm)

end Crisp.Types
end SquareKit.Cubical.SmoothModes
