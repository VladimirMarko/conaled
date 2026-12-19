import SquareKit.Internal.Cubical.SmoothFiberComparison
import SquareKit.Internal.Cubical.SmoothPathReapply

/-! Specialize the named counit with its two chosen evaluations.
Use the induced path classifier to recover the branch at the box. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax.PathCode
open CategoryTheory Limits IndexedTree Points StageFilling Vertical Mixed Flat Recenter
universe u
variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt} {D : N.Decoder E}
    (Z : Leaf D)

abbrev pointOps (N : PathCode F) := (F.operations.pull N.h).pull N.marked.square
abbrev pointRead (N : PathCode F) := Evaluation.fromOps (pointOps N)
abbrev pathRead (N : PathCode F) := Evaluation.fromOps (pathOps N.marked.over (pointOps N))

abbrev Counit :=
  AtType.Extended E (Z.U.counit_along N.marked.over (pointOps N))
    (pathOps N.marked.over (pointOps N)) (Vertical.small_fibers (SmallFibers.pull
      (SmallFibers.pull N.small N.h) N.marked.square))
    (Z.H.post (counitPath (pointOps N) N.ends)) (Flat.box (proj N.t N.ends))

namespace Fiber
variable {Z} {K : Presheaf.Context.{u+1}} {A : Ordinary.{u+1}} {p : A ⟶ δ K}
    {s : K ⟶ F.codes} {f : A ⟶ F.total} {h : IsPullback f p F.family (delta s)}
    (X : Fiber Z h)

abbrev pathSquare := pathMap_square X.right X.atEnd X.M.over N.marked.over
abbrev points := N.pointRead.pull X.right
abbrev pathsAt := N.pathRead.pull X.pathSquare
abbrev counitEnds : Bool → (space (proj X.t X.ends) ⟶ paths X.t X.ends) :=
  Bool.rec (X.U.decode ≫ X.points.path X.ends) X.pathsAt.read

theorem counit_along :
    Along (proj X.t X.ends) (source X.t X.ends) X.counitEnds := by
  constructor
  intro n
  cases n
  · exact (Category.assoc _ _ _).trans ((congrArg (X.U.decode ≫ ·) (X.points.path_over (a := X.ends))).trans
      X.U.laws.over)
  · exact X.pathsAt.over

variable (U : Counit Z) (J : Line (space (proj X.t X.ends)) (paths X.t X.ends))
abbrev datumLine := X.H.post (X.points.path X.ends)

abbrev CounitBranch :=
  U.branch.Reapplied (AtType.on_leaf (i := Flat.box (proj X.t X.ends)) X.counit_along)
    s (f.app here) ((pathMap X.right.w X.atEnd).app here) (p.app here)
    (Marked.projection X.q X.t X.ends) X.M.reflIndex (pathMap X.right.w X.atEnd)
    X.datumLine (J.reindex (Flat.box (proj X.t X.ends)))

theorem datum_change :
    X.datumLine.post (pathMap X.right.w X.atEnd) =
      (Z.H.post (N.pointRead.path N.ends)).reindex (delta (f.app here)) :=
  (congrArg X.H.post (N.pointRead.path_change X.right X.atEnd)).trans
    (congrArg (Line.post · (N.pointRead.path N.ends)) X.compute)

theorem datum_above :
    X.datumLine.Above (proj X.t X.ends)
      (Line.const (delta X.M.reflIndex ≫ Flat.box (proj X.t X.ends) ≫ source X.t X.ends)) := by
  have t := X.U.intro_over
  rw [X.path] at t
  have e : delta X.M.reflIndex ≫ Flat.box (proj X.t X.ends) ≫ source X.t X.ends = delta (X.x.app here) :=
    (Category.assoc _ _ _).symm.trans t
  intro W I z j
  exact (congrArg (fun w => atLabel w (X.H.val z j)) (X.points.path_over (a := X.ends))).trans
    ((X.above z j).trans (congrArg (fun w => atLabel w z) e.symm))

theorem counit :
    ∃ J : Line (space (proj X.t X.ends)) (paths X.t X.ends),
      J.Above (proj X.t X.ends) (Line.const (source X.t X.ends)) ∧
      J.atEnd false = X.U.decode ≫ X.points.path X.ends ∧ J.atEnd true = X.pathsAt.read ∧
      J.post (pathMap X.right.w X.atEnd) = U.line.reindex (onSource X.right X.atEnd X.M.over N.marked.over) ∧
      Nonempty (X.CounitBranch U J) := by
  obtain ⟨J, o, d, g, r⟩ := counit_change X.right X.M.over N.marked.over X.atEnd
    N.pointRead N.pathRead X.laws U.above U.start U.finish
  let j := (pathMap X.right.w X.atEnd).app here
  have l : Flat.box (proj X.t X.ends) ≫ onSource X.right X.atEnd X.M.over N.marked.over =
      delta j ≫ Flat.box (proj N.t N.ends) := mapTrees_leaf _
  exact ⟨J, o, d, g, r, U.reapply (h.app here) X.rest X.M.diagonal X.diag X.counit_along
    X.pathSquare l X.datum_above o d g X.datum_change r⟩

end Fiber
end SquareKit.Cubical.SmoothModes.Crisp.Syntax.PathCode
