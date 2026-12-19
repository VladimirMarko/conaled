import Examples.SmoothFiberComparison
import SquareKit.Internal.Cubical.SmoothFiberNatural

/-! Specialize at two names, then change their shared parameter.
Use the line returned by the original application of the rule. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothFiberRestriction
open CategoryTheory Limits SquareKit.Cubical.SmoothModes Crisp Crisp.Syntax
  IndexedTree Points StageFilling Vertical Mixed Flat Recenter PathCode
universe u
variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt} {D : N.Decoder E}
    {Z : Leaf D} {K L : SquareKit.Cubical.Presheaf.Context.{u+1}} {A B A' B' : Ordinary.{u+1}}
    {p : A ⟶ δ K} {q : B ⟶ δ L} {s : L ⟶ F.codes} {f : B ⟶ F.total}
    {h : IsPullback f q F.family (delta s)} {σ : K ⟶ L} {m : A ⟶ B}
    (k : IsPullback m p q (delta σ)) (Y : Fiber Z h)

theorem fresh :
    ∃ (X : Fiber Z (composite k h)) (C : Fiber.Change k X Y),
      Y.U.laws.Restricts X.U.laws (onSource C.right C.ends X.M.over Y.M.over)
        (onTarget C.right C.ends) ∧
      X.H.post (onTarget C.right C.ends) = Y.H.reindex (delta (m.app here)) ∧
      X.inductionAt.l = σ ≫ Y.inductionAt.l := by
  obtain ⟨X⟩ := PathCode.fiber Z (composite k h)
  obtain ⟨C⟩ := Fiber.change k X Y
  exact ⟨X, C, C.laws, C.compute, Category.assoc _ _ _⟩

variable {k Y} {X : Fiber Z (composite k h)}
    {p' : A' ⟶ δ K} {q' : B' ⟶ δ L} {s' : L ⟶ F.codes} {f' : B' ⟶ F.total}
    {h' : IsPullback f' q' F.family (delta s')} {m' : A' ⟶ B'}
    {k' : IsPullback m' p' q' (delta σ)} {X' : Fiber Z (composite k' h')} {Y' : Fiber Z h'}
    (C : Fiber.Change k X Y) (R : Fiber.Change k' X' Y')
    {a : A ⟶ A'} {b : B ⟶ B'} (ha : a ≫ p' = p) (hb : b ≫ q' = q) (z : a ≫ m' = m ≫ b)

include ha hb z in
theorem at_square :
    ∃ (w : Y.B ⟶ Y'.B) (u : Y.C ⟶ Y'.C) (v : u ≫ Y'.t = Y.t ≫ delta (w.app here))
      (e : ∀ j, Y.ends j ≫ u = delta (w.app here) ≫ Y'.ends j)
      (S : PathComposite (Flat.target Y'.t Y'.ends) (delta (b.app here ≫ Y'.x.app here))
        (Y.H.post (mapBoxPath v e)) (Y'.H.reindex (delta (b.app here))).reverse)
      (U : AtType.Extended Y.inductionAt (Y.U.natural_along v e Y'.U)
        (targetOps Y'.M.over (((F.operations.pull h').pull Y'.first).pull Y'.M.square).lawful)
        (Vertical.small_fibers (Flat.small (SmallFibers.pull
          (SmallFibers.pull (SmallFibers.pull N.small h') Y'.first) Y'.M.square)))
        S.path (Flat.box (proj Y.t Y.ends)))
      (i : X.B ⟶ X'.B) (j : X.C ⟶ X'.C) (y : j ≫ X'.t = X.t ≫ delta (i.app here))
      (x : ∀ n, X.ends n ≫ j = delta (i.app here) ≫ X'.ends n)
      (J : Line (space (proj X.t X.ends)) (paths (Flat.display X'.t) (introEnds X'.t X'.ends))),
      i ≫ X'.l = X.l ≫ a ∧ j ≫ X'.j = X.j ≫ i ∧ w ≫ Y'.l = Y.l ≫ b ∧ u ≫ Y'.j = Y.j ≫ w ∧
      J.atEnd false = X.U.decode ≫ mapBoxPath y x ∧ J.atEnd true = mapPathBox y x ≫ X'.U.decode ∧
      J.post (onTarget R.right R.ends) = U.line.reindex (onSource C.right C.ends X.M.over Y.M.over) := by
  obtain ⟨w, u, v, e, S, l, r, _, t, ⟨U⟩⟩ := Y.natural Y' hb
  obtain ⟨i, j, y, x, J, p₀, p₁, _, _, _, d, g, o⟩ :=
    C.natural R ha z v e l r t U.above U.start U.finish
  exact ⟨w, u, v, e, S, U, i, j, y, x, J, p₀, p₁, r, t, d, g, o⟩

end Examples.SmoothFiberRestriction
