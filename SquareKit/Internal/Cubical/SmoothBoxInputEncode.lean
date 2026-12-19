import SquareKit.Internal.Cubical.SmoothBoxInputChange
import SquareKit.Internal.Cubical.SmoothMotiveInduction

/-! Identify the first application at one rule with the branch used by
the decoder. Read the two primitives of the next induction by transport. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax.BoxInput
open CategoryTheory Limits IndexedTree Points StageFilling Vertical Mixed Flat Recenter
universe u v
variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt}
    {I J K L M T : Type v}

theorem second_target (N : PathCode F) : second N = Motive.target N := by
  have e := N.code.innerCode.unit_square.w
  erw [Motive.target, Flat.inner, Category.assoc, e, ← Category.assoc,
    source, Flat.box, Flat.display, leaf_over]
  rfl

variable (D : N.Decoder E)

theorem same_refl : refl N = D.base := by
  refine N.marked.boxPaths.line_ext ?_ ?_
  · exact (refl_over N).trans
      (D.based.base.symm.trans (congrArg (· ≫ N.marked.boxPaths.display) D.point))
  · exact (refl_line N).trans
      (D.based.line.symm.trans (congrArg N.marked.boxPaths.line D.point))

variable {r : Valuation N I J} (S : Run E r (boxPath I J))

theorem same_branch :
    S.parameter = D.branch.parameter ∧ S.firstMap = D.branch.firstMap ∧
    S.pathMap = D.branch.pathMap ∧ S.value = D.branch.value ∧ S.beta = D.branch.beta :=
  Comparison.same (c := N.marked.box_small (SmallFibers.pull N.small N.h))
    S D.branch (second_target N) (same_refl D)

abbrev encode := D.based.transport.atEnd true

theorem encoded {U : Motive.Scope.{v}} (s : Motive.Valuation D U) :
    S.value ≫ encode D = Motive.eval s .encodeBoxPath ∧
    S.beta.post (encode D) = (Syntax.Datum.diagonal D).mapped := by
  obtain ⟨u, t⟩ := (same_branch D S).2.2.2
  exact ⟨(congrArg (· ≫ encode D) u).trans (congrArg (D.branch.value ≫ ·) D.based.encode.symm),
    (congrArg (fun L => Line.post L (encode D)) t).trans
      (congrArg D.branch.beta.post D.based.encode.symm)⟩

theorem at_refl :
    (D.based.transport.reindex (refl N)).reverse = (Syntax.Datum.diagonal D).transport :=
  congrArg (fun z => (D.based.transport.reindex z).reverse) ((same_refl D).trans D.point.symm)

theorem composite :
    ∃ C : PathComposite N.code.innerCode.display (Syntax.Datum.base N)
      (S.beta.post (encode D)) (D.based.transport.reindex (refl N)).reverse,
      C.square = D.recovery.leftBase.square ∧ C.path = D.recovery.leftBase.path := by
  have h : S.beta.post (encode D) = D.branch.beta.post D.based.laws.inv :=
    (congrArg (fun L => Line.post L (encode D)) (same_branch D S).2.2.2.2).trans
      (congrArg D.branch.beta.post D.based.encode.symm)
  rw [h, at_refl D]
  exact ⟨D.recovery.leftBase, rfl, rfl⟩

end SquareKit.Cubical.SmoothModes.Crisp.Syntax.BoxInput
