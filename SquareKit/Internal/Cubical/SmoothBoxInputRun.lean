import SquareKit.Internal.Cubical.SmoothBoxInputValues
import SquareKit.Internal.Cubical.SmoothPathResultUnique

/-! Apply crisp induction to the path from the box of the first point
to the interpreted endpoint. Keep the entire propositional computation. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax.BoxInput
open CategoryTheory Limits IndexedTree Points StageFilling Vertical Mixed Flat Recenter
universe u v
variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt}
    {I J K L M T : Type v}

variable (E) (r : Valuation N I J) (a : Input I J)

abbrev Run := E.Result (N.marked.boxOps (F.operations.pull N.h))
  (N.marked.box_small (SmallFibers.pull N.small N.h)) (endpoint r a.endpoint)
  (datum r a.datum)

theorem run : Nonempty (Run E r a) :=
  E.run (N.marked.boxOps (F.operations.pull N.h))
    (N.marked.box_small (SmallFibers.pull N.small N.h))
    ((over r a.datum).trans (typed r a.endpoint).diagonal.symm)

variable {E r a} (S : Run E r a)

abbrev line := N.marked.boxPaths.line S.value
abbrev square := N.marked.boxPaths.line S.beta.traceMap

theorem line_over :
    (line S).Above (Flat.display N.q) (Line.const (projection N)) := by
  have e : (line S).Above (Flat.display N.q)
      (Line.const (S.value ≫ N.marked.boxPaths.display ≫ Flat.display N.q)) :=
    N.marked.boxPaths.line_above _
  rw [← Category.assoc, S.over, (typed r a.endpoint).over] at e
  exact @e

theorem line_left : (line S).atEnd false = projection N ≫ first N := by
  rw [line, Along.line_end, S.over]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ first N) (typed r a.endpoint).over)

theorem line_right : (line S).atEnd true = endpoint r a.endpoint := by
  rw [line, Along.line_end, S.over]
  exact Category.comp_id _

theorem compute :
    (square S).reindex (Vertical.insert _ false) = (line S).reindex (delta N.marked.reflIndex) ∧
    (square S).reindex (Vertical.insert _ true) = N.marked.boxPaths.line (datum r a.datum) := by
  constructor
  · exact (congrArg N.marked.boxPaths.line S.start).trans (Along.line_pre _ _ _)
  · exact congrArg N.marked.boxPaths.line S.finish

end SquareKit.Cubical.SmoothModes.Crisp.Syntax.BoxInput
