import SquareKit.Internal.Cubical.SmoothCompositePull
import SquareKit.Internal.Cubical.SmoothFiberNatural

/-! The mapped and reversed sides of the naturality computation
are carried to the corresponding sides at a changed function. -/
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
    {a : A ⟶ A'} {b : B ⟶ B'} (z : a ≫ m' = m ≫ b)
    {w : Y.B ⟶ Y'.B} {u : Y.C ⟶ Y'.C} (v : u ≫ Y'.t = Y.t ≫ delta (w.app here))
    (e : ∀ j, Y.ends j ≫ u = delta (w.app here) ≫ Y'.ends j)

    (S : PathComposite (Flat.target Y'.t Y'.ends) (delta (b.app here ≫ Y'.x.app here))
      (Y.H.post (mapBoxPath v e)) (Y'.H.reindex (delta (b.app here))).reverse)
    {i : X.B ⟶ X'.B} {j : X.C ⟶ X'.C} (y : j ≫ X'.t = X.t ≫ delta (i.app here))
    (x : ∀ n, X.ends n ≫ j = delta (i.app here) ≫ X'.ends n)
    (j₀ : i ≫ R.i = C.i ≫ w) (j₁ : j ≫ R.u = C.u ≫ u)
    (a₂ : X.x ≫ i = delta (a.app here) ≫ X'.x)

include z j₀ j₁ a₂ in
theorem square :
    ∃ T : PathComposite (Flat.target X'.t X'.ends) (delta (a.app here ≫ X'.x.app here))
        (X.H.post (mapBoxPath y x)) (X'.H.reindex (delta (a.app here))).reverse,
      T.square.post (onTarget R.right R.ends) = S.square.reindex (cylinderMap (delta (m.app here))) ∧
      T.path.post (onTarget R.right R.ends) = S.path.reindex (delta (m.app here)) := by
  have sq : mapBoxPath y x ≫ onTarget R.right R.ends = onTarget C.right C.ends ≫ mapBoxPath v e :=
    pathMap_commute (onMap_over y) (onMap_over v) (Flat.square C.right).w (Flat.square R.right).w
      (NatTrans.congr_app j₀ here) (onMap_commute y v C.right.w R.right.w (NatTrans.congr_app j₀ here) j₁)
      (mapped_ends y x) (mapped_ends v e) (change_ends C.right C.ends) (change_ends R.right R.ends)
  have p := X'.map_point Y' R.first.w R.lift
  have z₀ : delta (a.app here) ≫ delta (m'.app here) = delta (m.app here) ≫ delta (b.app here) :=
    congrArg delta (NatTrans.congr_app z here)
  have w₀ : delta (m.app here) ≫ delta (b.app here ≫ Y'.x.app here) =
      delta (a.app here ≫ X'.x.app here) ≫ delta (R.i.app here) := by
    have h : m.app here ≫ b.app here ≫ Y'.x.app here =
        (a.app here ≫ X'.x.app here) ≫ R.i.app here := by
      erw [Category.assoc, show X'.x.app here ≫ R.i.app here = m'.app here ≫ Y'.x.app here from
        NatTrans.congr_app p here, ← Category.assoc, ← Category.assoc,
        show a.app here ≫ m'.app here = m.app here ≫ b.app here from NatTrans.congr_app z here]
    exact congrArg delta h
  refine S.pull (target_square R.right R.ends X'.M.over Y'.M.over) w₀ ?_ ?_ ?_ ?_
  · have t : mapBoxPath y x ≫ Flat.target X'.t X'.ends =
        Flat.target X.t X.ends ≫ delta (i.app here) := pathMap_over _ _
    intro P I c d
    exact (congrArg (fun w => atLabel w (X.H.val c d)) t).trans
      ((congrArg (atLabel (delta (i.app here))) (X.above c d)).trans
        (congrArg (fun w => atLabel w c) (congrArg delta (NatTrans.congr_app a₂ here))))
  · exact fun c d => X'.above (atLabel (delta (a.app here)) c) (Chain.reverse d)
  · exact (congrArg X.H.post sq).trans (congrArg (Line.post · (mapBoxPath v e)) C.compute)
  · exact (congrArg (fun H => (Line.reindex H (delta (a.app here))).reverse) R.compute).trans
      (congrArg (fun w => (Y'.H.reindex w).reverse) z₀)

end SquareKit.Cubical.SmoothModes.Crisp.Syntax.PathCode.Fiber.Change
