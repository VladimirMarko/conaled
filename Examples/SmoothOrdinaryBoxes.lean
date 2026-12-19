import SquareKit.Internal.Cubical.SmoothOrdinaryBoxes

/-! Read the ordinary induction at a changed type and compare
two successive type changes with a fresh composite specialization. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothOrdinaryBoxes
open CategoryTheory Limits SquareKit.Cubical.SmoothModes Crisp Crisp.Syntax
  IndexedTree Points StageFilling Vertical Mixed Flat Recenter PathCode OrdinaryRecovery
universe u
variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt} {D : N.Decoder E}
    (R : OrdinaryRecovery D) (Z : Leaf D)
    {K L : SquareKit.Cubical.Presheaf.Context.{u+1}} {A C : Ordinary.{u+1}}
    {p : A ⟶ δ K} {q : C ⟶ δ L} {s : L ⟶ F.codes} {f : C ⟶ F.total}
    {h : IsPullback f q F.family (delta s)} (Y : Fiber Z h)

theorem specialize :
    ∃ (B : Boxes R Z) (T : Boxes.AtFiber B Y),
      T.comparison.decode = Y.U.decode ∧
      T.comparison.laws.inv = Y.U.laws.inv ∧
      T.comparison.laws.left = Y.U.laws.left ∧
      T.comparison.laws.right.post (onTarget Y.right Y.atEnd ≫ Z.n ≫ D.along) =
        ((PathCode.motive D).line (R.induction.lift.atEnd true)).reindex
          (onTarget Y.right Y.atEnd ≫ Z.n ≫ D.along) := by
  obtain ⟨B⟩ := R.boxes Z
  obtain ⟨T⟩ := B.at_fiber Y
  exact ⟨B, T, rfl, T.replacement.inv, T.replacement.left, T.right⟩

variable {R Z Y} {B : Boxes R Z} (T : Boxes.AtFiber B Y)

theorem computation :
    let j := onTarget Y.right Y.atEnd ≫ Z.n ≫ D.along
    let a := delta (f.app here) ≫ Flat.box F.family
    let L := R.induction.beta.reindex a
    (PathCode.motive D).line (L.atEnd false) =
      (T.comparison.laws.right.reindex T.comparison.refl).post j ∧
    (PathCode.motive D).line (L.atEnd true) = R.base.path.reindex a ∧
    R.decodeRefl.reindex a = Y.H.post j := by
  intro j a L
  obtain ⟨_, l, t, d⟩ := B.at_refl
  have e : (T.comparison.laws.right.reindex T.comparison.refl).post j =
      ((B.comparison.laws.right.reindex B.comparison.refl).post (Z.n ≫ D.along)).reindex
        (delta (f.app here)) := by
    refine (congrArg (fun H => (Line.reindex H Y.U.refl).post (Z.n ≫ D.along)) T.laws.right).trans ?_
    exact congrArg (fun m => (B.comparison.laws.right.reindex m).post (Z.n ≫ D.along)) Y.refl
  refine ⟨?_, (R.at_refl a).2.2, ?_⟩
  · exact (Along.line_pre _ _ _).trans ((congrArg (Line.reindex · (delta (f.app here))) l).trans e.symm)
  · exact (congrArg (Line.reindex · (delta (f.app here))) d).trans
      (congrArg (Line.post · (Z.n ≫ D.along)) Y.compute.symm)

variable {σ : K ⟶ L} {m : A ⟶ C} (k : IsPullback m p q (delta σ))
    (X : Fiber Z (composite k h))

theorem twice (S : Boxes.AtFiber B X) :
    ∃ c : Fiber.Change k X Y,
      T.comparison.laws.Restricts S.comparison.laws
        (onSource c.right c.ends X.M.over Y.M.over) (onTarget c.right c.ends) ∧
      X.H.post (onTarget c.right c.ends) = Y.H.reindex (delta (m.app here)) := by
  obtain ⟨c⟩ := Fiber.change k X Y
  exact ⟨c, T.change S c, c.compute⟩

end Examples.SmoothOrdinaryBoxes
