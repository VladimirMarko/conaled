import SquareKit.Internal.Cubical.SmoothMotiveValues
import SquareKit.Internal.Cubical.SmoothPathResultUnique

/-! Apply the same crisp rule to an interpreted motive and a specified
reading of its datum. The endpoints of the datum follow from typing. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax.Motive
open CategoryTheory Limits IndexedTree Points StageFilling Vertical Mixed Datum
universe u v
variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt}
    (D : N.Decoder E) {U V : Scope.{v}} {i j : Node}

abbrev DatumLine (N : PathCode F) :=
  Line (δ (F.total.obj here)) N.code.innerCode.space

variable {D} (r : Valuation D U) (a : Input U i j) {H : DatumLine N}
    (d : Reads (Datum.diagonal D) r.lines a.datum H)

abbrev Run (H : DatumLine N) :=
  AtType.PathResult E (along r a) (Marked.codeOps N.code.innerCode)
    N.code.innerCode.small H

include d in
theorem run : Nonempty (Run r a H) := by
  have l := d.typed r.valid
  refine AtType.path_result E (along r a) (Marked.codeOps N.code.innerCode)
    N.code.innerCode.small H l.above ?_
  intro b
  refine Eq.trans ?_ (at_diagonal r a b).symm
  cases b
  · exact l.start
  · exact l.finish

theorem interpret : ∃ H, Nonempty (Reads (Datum.diagonal D) r.lines a.datum H) ∧
    Nonempty (Run r a H) := by
  obtain ⟨H, ⟨u⟩⟩ := evaluate r.valid N.code.innerCode.filled a.datum
  exact ⟨H, ⟨u⟩, run r a u⟩

variable (S : Run r a H)

abbrev value := S.line (s := N.code.innerCode.small)

theorem output : (value r a S).Above N.code.innerCode.display (Line.const (target N)) ∧
    (value r a S).atEnd false = eval r a.left ∧ (value r a S).atEnd true = eval r a.right :=
  ⟨fun t k => S.above (s := N.code.innerCode.small) t k,
    S.endpoint (s := N.code.innerCode.small) false, S.endpoint (s := N.code.innerCode.small) true⟩

abbrev betaSquare := (along r a).line S.term.beta.traceMap

theorem beta_at (b : Bool) :
    (betaSquare r a S).reindex (Vertical.insert _ b) =
      (along r a).line (S.term.beta.atEnd b) :=
  ((along r a).line_pre _ _).symm

theorem computation :
    (betaSquare r a S).reindex (Vertical.insert _ false) =
      (value r a S).reindex (delta N.marked.reflIndex) ∧
    (betaSquare r a S).reindex (Vertical.insert _ true) = H := by
  have h := S.compute (s := N.code.innerCode.small)
  exact ⟨(beta_at r a S false).trans h.1, (beta_at r a S true).trans h.2⟩

theorem same_recovery (S : Run r (recovery U) D.recovery.leftBase.path) :
    S = D.recovery.crisp :=
  AtType.PathResult.unique S D.recovery.crisp

theorem recover :
    Nonempty (Reads (Datum.diagonal D) r.lines (recovery U).datum D.recovery.leftBase.path) ∧
    Nonempty (Run r (recovery U) D.recovery.leftBase.path) :=
  ⟨⟨Datum.chosen D r.lines⟩, run r (recovery U) (Datum.chosen D r.lines)⟩

end SquareKit.Cubical.SmoothModes.Crisp.Syntax.Motive
