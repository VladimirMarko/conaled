import SquareKit.Internal.Cubical.SmoothOrdinaryRecovery
import SquareKit.Internal.Cubical.SmoothRightRestriction
import SquareKit.Internal.Cubical.SmoothFiberRestriction

/-! Restrict ordinary path induction through the two named boxes
and change the type. Keep the same decoder and both its computations. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax.PathCode.OrdinaryRecovery
open CategoryTheory Limits IndexedTree Points StageFilling Vertical Mixed Flat Recenter
universe u
variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt} {D : N.Decoder E}
    (R : OrdinaryRecovery D) (Z : Leaf D)

structure Boxes where
  first : VerticalInverse.WithRight D.based.laws
  second : VerticalInverse.WithRight Z.U.laws
  outer : R.laws.Restricts first.laws N.code.outerCode.unit D.along
  inner : first.laws.Restricts second.laws N.code.innerCode.unit Z.n

theorem boxes : Nonempty (Boxes R Z) := by
  let V : VerticalInverse.WithRight D.laws := ⟨R.laws, R.encoder, R.left⟩
  obtain ⟨L, l⟩ := V.pull D.restricts D.square
  obtain ⟨M, m⟩ := L.pull Z.laws Z.square
  exact ⟨⟨L, M, l, m⟩⟩

namespace Boxes
variable {R Z} (B : Boxes R Z)

abbrev comparison : ReflexiveComparison N.t N.ends (N.x.app here) :=
  { Z.U with laws := B.second.laws }

theorem restricts :
    R.laws.Restricts B.comparison.laws (N.code.innerCode.unit ≫ N.code.outerCode.unit)
      (Z.n ≫ D.along) :=
  B.outer.paste B.inner

theorem at_refl :
    let j := Z.n ≫ D.along
    let L := R.induction.beta.reindex (Flat.box F.family)
    L.Above (motive D).display (Line.const (B.comparison.refl ≫ j)) ∧
    (motive D).line (L.atEnd false) =
      (B.comparison.laws.right.reindex B.comparison.refl).post j ∧
    (motive D).line (L.atEnd true) = R.base.path.reindex (Flat.box F.family) ∧
    R.decodeRefl.reindex (Flat.box F.family) = Z.H.post j := by
  have i : B.comparison.refl ≫ Z.n = D.based.reflBox := by
    have h := congrArg (fun T => Line.atEnd T true) Z.compute
    exact (congrArg (· ≫ Z.n) Z.finish.symm).trans
      (h.trans (D.branch.finish.trans D.point.symm))
  have l : B.comparison.refl ≫ Z.n ≫ D.along = Flat.box F.family ≫ R.point := by
    rw [← Category.assoc, i]
    exact R.atBox
  obtain ⟨o, a, b⟩ := R.at_refl (Flat.box F.family)
  intro j L
  unfold j
  erw [l]
  refine ⟨o, a.trans ?_, b, R.restrict.trans (at_boxes Z).2.2.symm⟩
  erw [← l]
  exact congrArg (Line.reindex · B.comparison.refl) B.restricts.right.symm

variable {K L : Presheaf.Context.{u+1}} {A C : Ordinary.{u+1}}
    {p : A ⟶ δ K} {q : C ⟶ δ L} {s : L ⟶ F.codes} {f : C ⟶ F.total}
    {h : IsPullback f q F.family (delta s)} (Y : Fiber Z h)

structure AtFiber where
  replacement : VerticalInverse.WithRight Y.U.laws
  laws : B.comparison.laws.Restricts replacement.laws
    (onSource Y.right Y.atEnd Y.M.over N.marked.over) (onTarget Y.right Y.atEnd)

theorem at_fiber : Nonempty (AtFiber B Y) := by
  obtain ⟨V, a⟩ := B.second.pull Y.laws (target_square Y.right Y.atEnd Y.M.over N.marked.over)
  exact ⟨⟨V, a⟩⟩

namespace AtFiber
variable {B Y} (T : AtFiber B Y)

abbrev comparison : ReflexiveComparison Y.t Y.ends (Y.x.app here) :=
  { Y.U with laws := T.replacement.laws }

theorem right :
    T.comparison.laws.right.post (onTarget Y.right Y.atEnd ≫ Z.n ≫ D.along) =
      ((motive D).line (R.induction.lift.atEnd true)).reindex
        (onTarget Y.right Y.atEnd ≫ Z.n ≫ D.along) := by
  rw [← R.right]
  exact (B.restricts.paste T.laws).right

variable {σ : K ⟶ L} {m : A ⟶ C} {k : IsPullback m p q (delta σ)}
    {X : Fiber Z (composite k h)} (S : AtFiber B X) (c : Fiber.Change k X Y)

theorem change :
    T.comparison.laws.Restricts S.comparison.laws
      (onSource c.right c.ends X.M.over Y.M.over) (onTarget c.right c.ends) := by
  refine T.laws.cancel ?_ (source_square Y.right Y.atEnd Y.M.over N.marked.over)
    (target_square Y.right Y.atEnd Y.M.over N.marked.over)
    (source_square c.right c.ends X.M.over Y.M.over) (target_square c.right c.ends X.M.over Y.M.over)
  rw [c.source_eq, c.target_eq]
  exact S.laws

end AtFiber
end Boxes
end SquareKit.Cubical.SmoothModes.Crisp.Syntax.PathCode.OrdinaryRecovery
