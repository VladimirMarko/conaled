import SquareKit.Internal.Cubical.SmoothFiberComparison
import SquareKit.Internal.Cubical.SmoothNaturalChange

/-! Compare a freshly specialized decoder at a composite name with
the restriction of the decoder at the outer name. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits IndexedTree Points StageFilling Vertical Mixed Flat Recenter
universe u

theorem VerticalInverse.Restricts.cancel
    {A B W X Y V S T U : Ordinary.{u}} {p : A ⟶ W} {q : B ⟶ W} {r : X ⟶ V} {s : Y ⟶ V}
    {i : S ⟶ U} {j : T ⟶ U} {f : A ⟶ B} {g : X ⟶ Y} {h : S ⟶ T}
    {v : VerticalInverse p q f} {w : VerticalInverse r s g} {z : VerticalInverse i j h}
    {a : X ⟶ A} {b : Y ⟶ B} {c : S ⟶ X} {d : T ⟶ Y} {σ : V ⟶ W} {τ : U ⟶ V}
    (l : v.Restricts w a b) (k : v.Restricts z (c ≫ a) (d ≫ b))
    (x : IsPullback a r p σ) (y : IsPullback b s q σ)
    (m : IsPullback c i r τ) (n : IsPullback d j s τ) :
    w.Restricts z c d := by
  obtain ⟨h', z', e⟩ := VerticalInverse.restrict_exists m n w
  obtain ⟨u, t⟩ := VerticalInverse.Restricts.unique (m.paste_horiz x) (n.paste_horiz y) k (l.paste e)
  subst h'
  cases eq_of_heq t
  exact e

theorem Flat.onTarget_eq {K L : Presheaf.Context.{u}} {A B : Ordinary.{u}}
    {p : A ⟶ δ K} {q : B ⟶ δ L} {s t : K ⟶ L} {m n : A ⟶ B}
    {a : Bool → (δ K ⟶ A)} {b : Bool → (δ L ⟶ B)}
    (h : IsPullback m p q (delta s)) (k : ∀ j, a j ≫ m = delta s ≫ b j)
    (l : IsPullback n p q (delta t)) (d : ∀ j, a j ≫ n = delta t ≫ b j)
    (e : m = n) (w : s = t) : onTarget h k = onTarget l d := by
  subst m s
  rfl

namespace Crisp.Syntax.PathCode.Fiber
variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt} {D : N.Decoder E}
    {Z : Leaf D} {K L : Presheaf.Context.{u+1}} {A B : Ordinary.{u+1}}
    {p : A ⟶ δ K} {q : B ⟶ δ L} {s : L ⟶ F.codes} {f : B ⟶ F.total}
    {h : IsPullback f q F.family (delta s)} {σ : K ⟶ L} {m : A ⟶ B}
    (k : IsPullback m p q (delta σ)) (X : Fiber Z (composite k h)) (Y : Fiber Z h)

structure Change where
  i : X.B ⟶ Y.B
  u : X.C ⟶ Y.C
  first : IsPullback i X.q Y.q (delta (m.app here))
  lift : i ≫ Y.l = X.l ≫ m
  second : u ≫ Y.j = X.j ≫ i
  right : IsPullback u X.t Y.t (delta (i.app here))
  ends : ∀ j, X.ends j ≫ u = delta (i.app here) ≫ Y.ends j
  first_eq : i ≫ Y.i = X.i
  second_eq : u ≫ Y.u = X.u

theorem change : Nonempty (Change k X Y) := by
  have a : IsPullback X.l X.q p (raw.map p ≫ Flat.eval (δ K)) := by
    erw [Flat.eval_constant, Category.comp_id]
    exact X.first
  have b : IsPullback Y.l Y.q q (raw.map q ≫ Flat.eval (δ L)) := by
    erw [Flat.eval_constant, Category.comp_id]
    exact Y.first
  obtain ⟨i, l, w, z⟩ := Triple.first_change a X.center b Y.center Y.M.point k X.M.point
  obtain ⟨u, r, t, e⟩ := X.M.change Y.M l z
  have d : i ≫ Y.i = X.i := by
    apply N.h.hom_ext
    · rw [Category.assoc, Y.lift, ← Category.assoc, w, X.lift, Category.assoc]
    · erw [Category.assoc, Y.left.w, ← Category.assoc, l.w, X.left.w, Category.assoc]
  refine ⟨i, u, l, w, t, r, e, d, N.marked.square.hom_ext ?_ ?_⟩
  · rw [Category.assoc, Y.second, ← Category.assoc, t, Category.assoc, d, X.second]
  · erw [Category.assoc, Y.right.w, ← Category.assoc, r.w, X.right.w, Category.assoc]
    exact congrArg (X.t ≫ ·) (congrArg delta (NatTrans.congr_app d here))

namespace Change
variable {k X Y} (C : Change k X Y)

theorem target_eq : onTarget C.right C.ends ≫ onTarget Y.right Y.atEnd = onTarget X.right X.atEnd := by
  exact (onTarget_comp C.right C.ends Y.right Y.atEnd).symm.trans
    (onTarget_eq _ _ _ _ C.second_eq (NatTrans.congr_app C.first_eq here))

theorem source_eq :
    onSource C.right C.ends X.M.over Y.M.over ≫ onSource Y.right Y.atEnd Y.M.over N.marked.over =
      onSource X.right X.atEnd X.M.over N.marked.over := by
  rw [← onSource_comp]
  have aux {u : X.C ⟶ N.C} {v : X.B ⟶ N.B} (r : IsPullback u X.t N.t (delta (v.app here)))
      (e : ∀ j, X.ends j ≫ u = delta (v.app here) ≫ N.ends j) (a : u = X.u) (b : v = X.i) :
      onSource r e X.M.over N.marked.over = onSource X.right X.atEnd X.M.over N.marked.over := by
    subst u v
    rfl
  exact aux _ _ C.second_eq C.first_eq

theorem laws :
    Y.U.laws.Restricts X.U.laws (onSource C.right C.ends X.M.over Y.M.over) (onTarget C.right C.ends) := by
  refine Y.laws.cancel ?_ (source_square Y.right Y.atEnd Y.M.over N.marked.over)
    (target_square Y.right Y.atEnd Y.M.over N.marked.over)
    (source_square C.right C.ends X.M.over Y.M.over) (target_square C.right C.ends X.M.over Y.M.over)
  rw [C.source_eq, C.target_eq]
  exact X.laws

theorem compute :
    X.H.post (onTarget C.right C.ends) = Y.H.reindex (delta (m.app here)) := by
  have e : (X.H.post (onTarget C.right C.ends)).post (onTarget Y.right Y.atEnd) =
      (Y.H.reindex (delta (m.app here))).post (onTarget Y.right Y.atEnd) := by
    exact (congrArg X.H.post C.target_eq).trans (X.compute.trans
      (congrArg (Line.reindex · (delta (m.app here))) Y.compute.symm))
  have z := X.map_point Y C.first.w C.lift
  have b : (X.H.post (onTarget C.right C.ends)).post (Flat.target Y.t Y.ends) =
      (Y.H.reindex (delta (m.app here))).post (Flat.target Y.t Y.ends) := by
    refine (congrArg X.H.post (target_square C.right C.ends X.M.over Y.M.over).w).trans ?_
    have a₁ : X.H.post (Flat.target X.t X.ends) = Line.const (delta (X.x.app here)) := Line.ext X.above
    have a₂ : Y.H.post (Flat.target Y.t Y.ends) = Line.const (delta (Y.x.app here)) := Line.ext Y.above
    exact (congrArg (Line.post · (delta (C.i.app here))) a₁).trans
      ((congrArg Line.const (congrArg delta (NatTrans.congr_app z here))).trans
        (congrArg (Line.reindex · (delta (m.app here))) a₂.symm))
  apply Line.ext
  intro P I a j
  exact Types.ext_of_isPullback (((target_square Y.right Y.atEnd Y.M.over N.marked.over).app P).app I)
    (congrArg (fun H => Line.val H a j) e) (congrArg (fun H => Line.val H a j) b)

end Change
end Crisp.Syntax.PathCode.Fiber
end SquareKit.Cubical.SmoothModes
