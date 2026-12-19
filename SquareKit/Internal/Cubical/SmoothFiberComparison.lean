import SquareKit.Internal.Cubical.SmoothComparisonPull
import SquareKit.Internal.Cubical.SmoothNamedCoherence

/-! Change the type name before supplying a function. Both comparisons
restrict the named ones, and the induction uses the original rule. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax.PathCode
open CategoryTheory Limits IndexedTree Points StageFilling Vertical Mixed Flat Recenter
universe u
variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt} {D : N.Decoder E}
    (Z : Leaf D) {K : Presheaf.Context.{u+1}} {A : Ordinary.{u+1}} {p : A ⟶ δ K}
    {s : K ⟶ F.codes} {f : A ⟶ F.total} (h : IsPullback f p F.family (delta s))

structure Fiber (h : IsPullback f p F.family (delta s)) where
  B : Ordinary.{u+1}
  C : Ordinary.{u+1}
  q : B ⟶ δ (A.obj here)
  l : B ⟶ A
  x : δ (A.obj here) ⟶ B
  first : IsPullback l q p (delta (p.app here))
  center : x ≫ l = Flat.eval A
  t : C ⟶ δ (B.obj here)
  j : C ⟶ B
  ends : Bool → (δ (B.obj here) ⟶ C)
  M : Marked q x t j ends
  i : B ⟶ N.B
  u : C ⟶ N.C
  left : IsPullback i q N.q (delta (f.app here))
  lift : i ≫ N.l = l ≫ f
  point : x ≫ i = delta (f.app here) ≫ N.x
  right : IsPullback u t N.t (delta (i.app here))
  second : u ≫ N.j = j ≫ i
  atEnd : ∀ k, ends k ≫ u = delta (i.app here) ≫ N.ends k
  rest : IsPullback ((pathMap right.w atEnd).app here) (Marked.projection q t ends)
    (Marked.projection N.q N.t N.ends) (f.app here)
  diag : M.reflIndex ≫ (pathMap right.w atEnd).app here = f.app here ≫ N.marked.reflIndex
  U : ReflexiveComparison t ends (x.app here)
  path : U.path = M.reflPath
  laws : Z.U.laws.Restricts U.laws (onSource right atEnd M.over N.marked.over) (onTarget right atEnd)
  refl : U.refl ≫ onTarget right atEnd = delta (f.app here) ≫ Z.U.refl
  H : Line (δ (A.obj here)) (paths (Flat.display t) (introEnds t ends))
  above : H.Above (Flat.target t ends) (Line.const (delta (x.app here)))
  start : H.atEnd false = introMap (proj t ends) U.path ≫ U.decode
  finish : H.atEnd true = U.refl
  compute : H.post (onTarget right atEnd) = Z.H.reindex (delta (f.app here))

theorem fiber : Nonempty (Fiber Z h) := by
  let q := pullback.snd p (delta (p.app here))
  have a : IsPullback (pullback.fst p (delta (p.app here))) q p (raw.map p ≫ Flat.eval (δ K)) := by
    erw [Flat.eval_constant, Category.comp_id]
    exact IsPullback.of_hasPullback _ _
  have b : IsPullback N.l N.q F.family (raw.map F.family ≫ Flat.eval (δ F.codes)) := by
    erw [Flat.eval_constant, Category.comp_id]
    exact N.h
  obtain ⟨x, ends, c, M⟩ := Triple.generic a (IsPullback.of_hasPullback q (delta (q.app here)))
  obtain ⟨i, l, w, z⟩ := Triple.first_change a c b N.center N.marked.point h M.point
  obtain ⟨u, r, k, t, g, e⟩ := M.change_paths N.marked l z
  have j := NatTrans.congr_app e here
  let R := E.pre (h.app here) g M.diagonal j
  obtain ⟨U, H, y, L, v, o, d, m, n⟩ := ReflexiveComparison.pull r k M.over N.marked.over
    (NatTrans.congr_app z here) Z.U Z.H Z.above Z.start Z.finish M.refl_over M.refl_line R.based
  exact ⟨⟨_, _, q, _, x, IsPullback.of_hasPullback _ _, c, _, _, ends, M, i, u, l, w, z, r, t,
    k, g, j, U, y, L, v, H, o, d, m, n⟩⟩

namespace Fiber
variable {Z h} (X : Fiber Z h)

abbrev inductionAt := E.pre (h.app here) X.rest X.M.diagonal X.diag

theorem map_point {L : Presheaf.Context.{u+1}} {G : FlatCodes.{u+1}} {O : PathCode G}
    {R : O.InductionAt} {T : O.Decoder R} {W : Leaf T} {B : Ordinary.{u+1}} {q : B ⟶ δ L}
    {g : B ⟶ G.total} {v : L ⟶ G.codes} {b : IsPullback g q G.family (delta v)}
    (Y : Fiber W b) {m : A ⟶ B} {w : X.B ⟶ Y.B}
    (e : w ≫ Y.q = X.q ≫ delta (m.app here)) (z : w ≫ Y.l = X.l ≫ m) :
    X.x ≫ w = delta (m.app here) ≫ Y.x := by
  apply Y.first.hom_ext
  · rw [Category.assoc, z, ← Category.assoc, X.center, Category.assoc, Y.center]
    exact (constantMode.adjunction.counit.naturality m).symm
  · rw [Category.assoc, e, ← Category.assoc, X.M.point, Category.id_comp, Category.assoc,
      Y.M.point, Category.comp_id]

variable {G : FlatCodes.{u+1}} {O : PathCode G} {R : O.InductionAt} {T : O.Decoder R}
    {W : Leaf T} {B : Ordinary.{u+1}} {q : B ⟶ δ K} {g : B ⟶ G.total} {v : K ⟶ G.codes}
    {b : IsPullback g q G.family (delta v)} (Y : Fiber W b) {m : A ⟶ B} (hm : m ≫ q = p)

include hm in
theorem natural :
    let Q := ((G.operations.pull b).pull Y.first).pull Y.M.square
    let small : SmallFibers.{u+1,u} Y.t := SmallFibers.pull (SmallFibers.pull (SmallFibers.pull O.small b) Y.first) Y.M.square
    ∃ (w : X.B ⟶ Y.B) (u : X.C ⟶ Y.C) (a : u ≫ Y.t = X.t ≫ delta (w.app here))
      (k : ∀ j, X.ends j ≫ u = delta (w.app here) ≫ Y.ends j)
      (S : PathComposite (Flat.target Y.t Y.ends) (delta (m.app here ≫ Y.x.app here))
        (X.H.post (mapBoxPath a k)) (Y.H.reindex (delta (m.app here))).reverse),
      w ≫ Y.q = X.q ≫ delta (m.app here) ∧ w ≫ Y.l = X.l ≫ m ∧
      X.x ≫ w = delta (m.app here) ≫ Y.x ∧ u ≫ Y.j = X.j ≫ w ∧
      Nonempty (AtType.Extended X.inductionAt (X.U.natural_along a k Y.U)
        (targetOps Y.M.over Q.lawful) (Vertical.small_fibers (Flat.small small))
        S.path (Flat.box (proj X.t X.ends))) := by
  intro Q small
  obtain ⟨w, e, z⟩ := lift_map X.first Y.first hm (NatTrans.congr_app hm here)
  have j := X.map_point Y e z
  obtain ⟨u, a, k, l⟩ := lift_endpoints X.M.square Y.M.square X.M.over Y.M.over X.M.left X.M.right
    Y.M.left Y.M.right e j
  obtain ⟨S, H⟩ := X.U.fixed_natural X.inductionAt (NatTrans.congr_app X.path here)
    X.H X.above X.start X.finish a k Y.U (NatTrans.congr_app j here)
    Y.M.over Q small Y.H Y.above Y.start Y.finish
  exact ⟨w, u, a, k, S, e, z, j, l, H⟩

end Fiber
end SquareKit.Cubical.SmoothModes.Crisp.Syntax.PathCode
