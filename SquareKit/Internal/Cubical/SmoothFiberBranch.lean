import SquareKit.Internal.Cubical.SmoothPathReapply
import SquareKit.Internal.Cubical.SmoothFiberSquare

/-! Recover the naturality branch at a change of the common parameter.
The new path family is classified through the original one. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax.PathCode.Fiber.Change
open CategoryTheory Limits IndexedTree Points StageFilling Vertical Mixed Flat Recenter
universe u
variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt} {D : N.Decoder E}
    {Z : Leaf D} {K L : Presheaf.Context.{u+1}} {A B A' B' : Ordinary.{u+1}}
    {p : A ⟶ δ K} {q : B ⟶ δ L} {s : L ⟶ F.codes} {f : B ⟶ F.total}
    {h : IsPullback f q F.family (delta s)} {σ : K ⟶ L} {m : A ⟶ B}
    {k : IsPullback m p q (delta σ)} {X : Fiber Z (composite k h)} {Y : Fiber Z h}
    {p' : A' ⟶ δ K} {q' : B' ⟶ δ L} {s' : L ⟶ F.codes} {f' : B' ⟶ F.total}
    {h' : IsPullback f' q' F.family (delta s')} {m' : A' ⟶ B'}
    {k' : IsPullback m' p' q' (delta σ)} {X' : Fiber Z (composite k' h')} {Y' : Fiber Z h'}
    (C : Change k X Y) (R : Change k' X' Y')
    {a : A ⟶ A'} {b : B ⟶ B'}
    {w : Y.B ⟶ Y'.B} {u : Y.C ⟶ Y'.C} (v : u ≫ Y'.t = Y.t ≫ delta (w.app here))
    (e : ∀ j, Y.ends j ≫ u = delta (w.app here) ≫ Y'.ends j)

    (S : PathComposite (Flat.target Y'.t Y'.ends) (delta (b.app here ≫ Y'.x.app here))
      (Y.H.post (mapBoxPath v e)) (Y'.H.reindex (delta (b.app here))).reverse)
    {i : X.B ⟶ X'.B} {j : X.C ⟶ X'.C} (y : j ≫ X'.t = X.t ≫ delta (i.app here))
    (x : ∀ n, X.ends n ≫ j = delta (i.app here) ≫ X'.ends n)

    (a₂ : X.x ≫ i = delta (a.app here) ≫ X'.x)
    (T : PathComposite (Flat.target X'.t X'.ends) (delta (a.app here ≫ X'.x.app here))
      (X.H.post (mapBoxPath y x)) (X'.H.reindex (delta (a.app here))).reverse)
    (path : T.path.post (onTarget R.right R.ends) = S.path.reindex (delta (m.app here)))
    (U : AtType.Extended Y.inductionAt (Y.U.natural_along v e Y'.U)
      (targetOps Y'.M.over (((F.operations.pull h').pull Y'.first).pull Y'.M.square).lawful)
      (Vertical.small_fibers (Flat.small (SmallFibers.pull
        (SmallFibers.pull (SmallFibers.pull N.small h') Y'.first) Y'.M.square)))
      S.path (Flat.box (proj Y.t Y.ends)))
    (J : Line (space (proj X.t X.ends)) (paths (Flat.display X'.t) (introEnds X'.t X'.ends)))
    (o : J.Above (Flat.target X'.t X'.ends) (Line.const (source X.t X.ends ≫ delta (i.app here))))
    (d : J.atEnd false = X.U.decode ≫ mapBoxPath y x)
    (g : J.atEnd true = mapPathBox y x ≫ X'.U.decode)
    (r : J.post (onTarget R.right R.ends) = U.line.reindex (onSource C.right C.ends X.M.over Y.M.over))

abbrev pathIndex := (pathMap C.right.w C.ends).app here

theorem diagonal :
    X.M.reflIndex ≫ C.pathIndex = m.app here ≫ Y.M.reflIndex :=
  NatTrans.congr_app (ReflexiveComparison.maps_refl_pre C.right.w C.ends
    (NatTrans.congr_app (X.map_point Y C.first.w C.lift) here)
    X.M.refl_over Y.M.refl_over X.M.refl_line Y.M.refl_line) here

abbrev Branch :=
  U.branch.Reapplied (AtType.on_leaf (i := Flat.box (proj X.t X.ends)) (X.U.natural_along y x X'.U))
    σ (m.app here) C.pathIndex (p.app here) (Marked.projection X.q X.t X.ends) X.M.reflIndex
    (onTarget R.right R.ends) T.path (J.reindex (Flat.box (proj X.t X.ends)))

include a₂ path o d g r in
theorem branch : Nonempty (C.Branch R v e S y x T U J) := by
  have rest : IsPullback C.pathIndex (Marked.projection X.q X.t X.ends)
      (Marked.projection Y.q Y.t Y.ends) (m.app here) :=
    ((pathMap_square C.right C.ends X.M.over Y.M.over).app here).paste_vert (C.first.app here)
  have l : Flat.box (proj X.t X.ends) ≫ onSource C.right C.ends X.M.over Y.M.over =
      delta C.pathIndex ≫ Flat.box (proj Y.t Y.ends) := mapTrees_leaf _
  have p₀ : (J.reindex (Flat.box (proj X.t X.ends))).post (onTarget R.right R.ends) =
      U.branch.line.reindex (delta C.pathIndex) := by
    rw [← U.restrict]
    exact (congrArg (Line.reindex · (Flat.box (proj X.t X.ends))) r).trans
      (congrArg U.line.reindex l)
  refine U.branch.reapply (k.app here) rest X.M.diagonal C.diagonal _
    (target_square R.right R.ends X'.M.over Y'.M.over) ?_ T.path _ ?_ ?_ path p₀
  · intro n
    have b := congrArg (fun H => Line.atEnd H n) p₀
    change (Flat.box (proj X.t X.ends) ≫ J.atEnd n) ≫ onTarget R.right R.ends =
      delta C.pathIndex ≫ U.branch.line.atEnd n at b
    rw [U.branch.endpoint] at b
    cases n
    · rw [d] at b
      exact b
    · rw [g] at b
      exact b
  · have t := X.U.intro_over
    rw [X.path] at t
    have z : delta X.M.reflIndex ≫ Flat.box (proj X.t X.ends) ≫ source X.t X.ends ≫ delta (i.app here) =
        delta (a.app here ≫ X'.x.app here) := by
      erw [← Category.assoc, ← Category.assoc]
      exact (congrArg (· ≫ delta (i.app here)) t).trans (congrArg delta (NatTrans.congr_app a₂ here))
    intro P I c n
    exact (T.above c n).trans (congrArg (fun f => atLabel f c) z.symm)
  · exact fun c n => o (atLabel (Flat.box (proj X.t X.ends)) c) n

end SquareKit.Cubical.SmoothModes.Crisp.Syntax.PathCode.Fiber.Change
