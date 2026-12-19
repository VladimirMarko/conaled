import Examples.SmoothFiberRestriction
import SquareKit.Internal.Cubical.SmoothFiberBranch

/-! Specialize at two names, then change their shared parameter.
Compare the ordinary line and the full computation of its branch. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothFiberSquare
open CategoryTheory Limits SquareKit.Cubical.SmoothModes Crisp Crisp.Syntax
  IndexedTree Points StageFilling Vertical Mixed Flat Recenter PathCode
universe u
variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt} {D : N.Decoder E}
    {Z : Leaf D} {K L : SquareKit.Cubical.Presheaf.Context.{u+1}} {A B A' B' : Ordinary.{u+1}}
    {p : A ⟶ δ K} {q : B ⟶ δ L} {s : L ⟶ F.codes} {f : B ⟶ F.total}
    {h : IsPullback f q F.family (delta s)} {σ : K ⟶ L} {m : A ⟶ B}
    (k : IsPullback m p q (delta σ)) (Y : Fiber Z h)

variable {k Y} {X : Fiber Z (composite k h)}
    {p' : A' ⟶ δ K} {q' : B' ⟶ δ L} {s' : L ⟶ F.codes} {f' : B' ⟶ F.total}
    {h' : IsPullback f' q' F.family (delta s')} {m' : A' ⟶ B'}
    {k' : IsPullback m' p' q' (delta σ)} {X' : Fiber Z (composite k' h')} {Y' : Fiber Z h'}
    (C : Fiber.Change k X Y) (R : Fiber.Change k' X' Y')
    {a : A ⟶ A'} {b : B ⟶ B'} (ha : a ≫ p' = p) (hb : b ≫ q' = q) (z : a ≫ m' = m ≫ b)

include ha hb z in
theorem change_datum :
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
      (T : PathComposite (Flat.target X'.t X'.ends) (delta (a.app here ≫ X'.x.app here))
        (X.H.post (mapBoxPath y x)) (X'.H.reindex (delta (a.app here))).reverse)
      (J : Line (space (proj X.t X.ends)) (paths (Flat.display X'.t) (introEnds X'.t X'.ends))),
      i ≫ X'.l = X.l ≫ a ∧ j ≫ X'.j = X.j ≫ i ∧ w ≫ Y'.l = Y.l ≫ b ∧ u ≫ Y'.j = Y.j ≫ w ∧
      T.square.post (onTarget R.right R.ends) = S.square.reindex (cylinderMap (delta (m.app here))) ∧
      T.path.post (onTarget R.right R.ends) =
        ((AtType.on_leaf (i := Flat.box (proj Y.t Y.ends))
          (Y.U.natural_along v e Y'.U)).line (U.branch.term.beta.atEnd true)).reindex (delta (m.app here)) ∧
      J.atEnd false = X.U.decode ≫ mapBoxPath y x ∧ J.atEnd true = mapPathBox y x ≫ X'.U.decode ∧
      J.post (onTarget R.right R.ends) = U.line.reindex (onSource C.right C.ends X.M.over Y.M.over) ∧
      ∃ B : C.Branch R v e S y x T U J,
        let D := AtType.on_leaf (i := Flat.box (proj X.t X.ends)) (X.U.natural_along y x X'.U)
        let G := AtType.on_leaf (i := Flat.box (proj Y.t Y.ends)) (Y.U.natural_along v e Y'.U)
        D.line B.datum = T.path ∧ D.line B.term.value = J.reindex (Flat.box (proj X.t X.ends)) ∧
        B.term.parameter = σ ≫ U.branch.term.parameter ∧
        (D.line B.term.beta.traceMap).post (onTarget R.right R.ends) =
          (G.line U.branch.term.beta.traceMap).reindex (cylinderMap (delta (m.app here))) := by
  obtain ⟨w, u, v, e, S, l, r, _, t, ⟨U⟩⟩ := Y.natural Y' hb
  obtain ⟨i, j, y, x, p₀, p₁, j₀, j₁, a₂⟩ := C.lift_square R ha z v l r t
  obtain ⟨T, sq, path⟩ := C.square R z v e S y x j₀ j₁ a₂
  obtain ⟨J, hJ, d, g, o⟩ := natural_change y v (NatTrans.congr_app j₀ here) j₁ x e C.ends R.ends
    C.right R.right X.M.over X'.M.over Y.M.over Y'.M.over C.laws R.laws U.above U.start U.finish
  obtain ⟨B⟩ := C.branch R v e S y x a₂ T path U J hJ d g o
  exact ⟨w, u, v, e, S, U, i, j, y, x, T, J, p₀, p₁, r, t, sq,
    path.trans (congrArg (Line.reindex · (delta (m.app here))) U.branch.compute.2.symm), d, g, o,
    B, B.read, B.result, B.parameter, B.square⟩

end Examples.SmoothFiberSquare
