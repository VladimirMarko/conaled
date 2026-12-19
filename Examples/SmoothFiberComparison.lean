import Examples.SmoothNamedCoherence
import SquareKit.Internal.Cubical.SmoothFiberComparison

/-! Use two names in one parameter context with one decoder.
Read both homotopies all the way back to the ordinary comparison. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothFiberComparison
open CategoryTheory Limits SquareKit.Cubical.SmoothModes Crisp Crisp.Syntax
  IndexedTree Points StageFilling Vertical Mixed Flat Recenter SmoothOpenCode
universe u
variable {K : SquareKit.Cubical.Presheaf.Context.{u+1}}

theorem actual (s v : K ⟶ flatCodes.{u}.codes) :
    ∃ (N : PathCode flatCodes.{u}) (E : N.InductionAt) (D : N.Decoder E) (Z : PathCode.Leaf D),
      N.Induces Types.own E ∧
      Nonempty (PathCode.Fiber Z (IsPullback.of_hasPullback flatCodes.family (delta s))) ∧
      Nonempty (PathCode.Fiber Z (IsPullback.of_hasPullback flatCodes.family (delta v))) := by
  obtain ⟨N, E, D, _, H, ⟨Z⟩⟩ := SmoothNamedCoherence.actual.{u}
  exact ⟨N, E, D, Z, H, PathCode.fiber Z _, PathCode.fiber Z _⟩

variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt} {D : N.Decoder E}
    {Z : PathCode.Leaf D} {A : Ordinary.{u+1}} {p : A ⟶ δ K}
    {s : K ⟶ F.codes} {f : A ⟶ F.total} {h : IsPullback f p F.family (delta s)}
    (X : PathCode.Fiber Z h)

theorem restrict :
    let i := onSource X.right X.atEnd X.M.over N.marked.over ≫
      N.code.innerCode.unit ≫ N.code.outerCode.unit
    let j := onTarget X.right X.atEnd ≫ Z.n ≫ D.along
    D.laws.Restricts X.U.laws i j ∧
      X.H.post j = (D.branch.beta.post D.along).reindex (delta (f.app here)) ∧
      X.inductionAt.l = s ≫ E.l := by
  intro i j
  obtain ⟨_, l, e⟩ := PathCode.at_boxes Z
  exact ⟨l.paste X.laws, (congrArg (Line.post · (Z.n ≫ D.along)) X.compute).trans
    (congrArg (Line.reindex · (delta (f.app here))) e), rfl⟩

variable {B : Ordinary.{u+1}} {q : B ⟶ δ K} {g : B ⟶ F.total} {v : K ⟶ F.codes}
    {b : IsPullback g q F.family (delta v)} (Y : PathCode.Fiber Z b) {m : A ⟶ B} (hm : m ≫ q = p)

include hm in
theorem at_function :
    ∃ (w : X.B ⟶ Y.B) (u : X.C ⟶ Y.C) (a : u ≫ Y.t = X.t ≫ delta (w.app here))
      (k : ∀ j, X.ends j ≫ u = delta (w.app here) ≫ Y.ends j)
      (S : PathComposite (Flat.target Y.t Y.ends) (delta (m.app here ≫ Y.x.app here))
        (X.H.post (mapBoxPath a k)) (Y.H.reindex (delta (m.app here))).reverse)
      (U : AtType.Extended X.inductionAt (X.U.natural_along a k Y.U)
        (targetOps Y.M.over (((F.operations.pull b).pull Y.first).pull Y.M.square).lawful)
        (Vertical.small_fibers (Flat.small (SmallFibers.pull
          (SmallFibers.pull (SmallFibers.pull N.small b) Y.first) Y.M.square)))
        S.path (Flat.box (proj X.t X.ends))),
      w ≫ Y.l = X.l ≫ m ∧ u ≫ Y.j = X.j ≫ w ∧
      U.line.atEnd false = X.U.decode ≫ mapBoxPath a k ∧
      U.line.atEnd true = mapPathBox a k ≫ Y.U.decode ∧
      U.line.reindex (Flat.box (proj X.t X.ends)) = U.branch.line ∧
      (AtType.on_leaf (i := Flat.box (proj X.t X.ends))
        (X.U.natural_along a k Y.U)).line (U.branch.term.beta.atEnd true) = S.path := by
  obtain ⟨w, u, a, k, S, _, z, _, d, ⟨U⟩⟩ := X.natural Y hm
  exact ⟨w, u, a, k, S, U, z, d, U.start, U.finish, U.restrict, U.branch.compute.2⟩

end Examples.SmoothFiberComparison
