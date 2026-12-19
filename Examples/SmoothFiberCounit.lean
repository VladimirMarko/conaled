import Examples.SmoothNamedCoherence
import SquareKit.Internal.Cubical.SmoothFiberCounit

/-! Read both counits at a chosen type name. Compare the line at
a free path input, its branch at the box and its induction square. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothFiberCounit
open CategoryTheory Limits SquareKit.Cubical.SmoothModes Crisp Crisp.Syntax
  IndexedTree Points StageFilling Vertical Mixed Flat Recenter PathCode
universe u
variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt} {D : N.Decoder E}
    {Z : Leaf D} {K : SquareKit.Cubical.Presheaf.Context.{u+1}} {A : Ordinary.{u+1}}
    {p : A ⟶ δ K} {s : K ⟶ F.codes} {f : A ⟶ F.total} {h : IsPullback f p F.family (delta s)}
    (X : Fiber Z h)

theorem evaluations :
    X.points.read ≫ X.u = Flat.change X.right ≫ exit (pointOps N) ∧
    X.pathsAt.read ≫ pathMap X.right.w X.atEnd =
      onSource X.right X.atEnd X.M.over N.marked.over ≫ exit (pathOps N.marked.over (pointOps N)) ∧
    Flat.box X.t ≫ X.points.read = Flat.eval X.C ∧
    Flat.box (proj X.t X.ends) ≫ X.pathsAt.read = Flat.eval (paths X.t X.ends) :=
  ⟨N.pointRead.pull_read X.right, N.pathRead.pull_read X.pathSquare, X.points.leaf, X.pathsAt.leaf⟩

theorem named (V : Leaf D) : Nonempty (Counit V) := V.counit

theorem compare (U : Counit Z) {W : Ordinary.{u+1}} (z : W ⟶ space (proj X.t X.ends)) :
    ∃ (J : Line (space (proj X.t X.ends)) (paths X.t X.ends))
      (B : X.CounitBranch U J),
      let d := AtType.on_leaf (i := Flat.box (proj X.t X.ends)) X.counit_along
      let e := AtType.on_leaf (i := Flat.box (proj N.t N.ends))
        (Z.U.counit_along N.marked.over (pointOps N))
      (J.reindex z).atEnd false = z ≫ X.U.decode ≫ X.points.path X.ends ∧
      (J.reindex z).atEnd true = z ≫ X.pathsAt.read ∧
      (J.reindex z).post (pathMap X.right.w X.atEnd) =
        U.line.reindex (z ≫ onSource X.right X.atEnd X.M.over N.marked.over) ∧
      d.line B.datum = X.H.post (X.points.path X.ends) ∧
      d.line B.term.value = J.reindex (Flat.box (proj X.t X.ends)) ∧
      B.term.parameter = s ≫ U.branch.term.parameter ∧
      (d.line B.term.beta.traceMap).post (pathMap X.right.w X.atEnd) =
        (e.line U.branch.term.beta.traceMap).reindex (cylinderMap (delta (f.app here))) := by
  obtain ⟨J, _, a, b, c, ⟨B⟩⟩ := X.counit U
  refine ⟨J, B, ?_⟩
  intro d e
  exact ⟨congrArg (z ≫ ·) a, congrArg (z ≫ ·) b,
    congrArg (Line.reindex · z) c, B.read, B.result, B.parameter, B.square⟩

end Examples.SmoothFiberCounit
