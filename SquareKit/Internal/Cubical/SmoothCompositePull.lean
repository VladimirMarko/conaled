import SquareKit.Internal.Cubical.SmoothCompositeChange
import SquareKit.Internal.Cubical.SmoothCohereChange

/-! Lift a specified composition square given both changed sides.
In particular the composite path is the restriction of the old one. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.PathComposite
open CategoryTheory Limits IndexedTree Box PathStart
universe u
variable {W V M N P Q : Ordinary.{u}} {p : M ⟶ W} {q : N ⟶ V}
    {w : P ⟶ W} {v : Q ⟶ V} {f : P ⟶ Q} {g : M ⟶ N} {s : W ⟶ V}
    {L R : Line P M} {A B : Line Q N}
    (C : PathComposite q v A B) (h : IsPullback g p q s) (e : f ≫ v = w ≫ s)
    (a : L.Above p (Line.const w)) (b : R.Above p (Line.const w))
    (l : L.post g = A.reindex f) (r : R.post g = B.reindex f)

include h e a b l r in
theorem pull :
    ∃ D : PathComposite p w L R,
      D.square.post g = C.square.reindex (cylinderMap f) ∧ D.path.post g = C.path.reindex f := by
  let z := parameter (Extent.top P) ≫ w
  have u : cylinderMap f ≫ parameter (Extent.top Q) ≫ v = z ≫ s := by
    change (parameter (Extent.top P) ≫ f) ≫ v = (parameter (Extent.top P) ≫ w) ≫ s
    rw [Category.assoc, e, Category.assoc]
  have t (H : Line P M) (o : H.Above p (Line.const w)) : H.traceMap ≫ p = z :=
    (Line.traceMap_post H p).symm.trans (congrArg Line.traceMap
      (show H.post p = Line.const w from Line.ext o))
  have i : L.traceMap ≫ g = cylinderMap f ≫ A.traceMap :=
    (Line.traceMap_post L g).symm.trans (congrArg Line.traceMap l)
  have j : R.reverse.traceMap ≫ g = cylinderMap f ≫ B.reverse.traceMap :=
    (Line.traceMap_post R.reverse g).symm.trans (congrArg (fun H => H.reverse.traceMap) r)
  obtain ⟨S, o, d, k, y⟩ := Flat.pull_join h u (t L a) (t R.reverse (fun x j => b x (Chain.reverse j)))
    i j C.vertical C.left C.right
  have top : S.reindex (Vertical.insert P true) = Line.const (L.atEnd true) := by
    have p₀ : (S.reindex (Vertical.insert P true)).post g = (Line.const (L.atEnd true)).post g :=
      (congrArg (Line.reindex · (Vertical.insert P true)) y).trans
        ((congrArg (Line.reindex · f) C.top).trans
          (congrArg (fun H : Line P N => Line.const (H.atEnd true)) l.symm))
    apply Line.ext
    intro X I x j
    exact Types.ext_of_isPullback ((h.app X).app I)
      (congrArg (fun H => Line.val H x j) p₀)
      ((o (atLabel (Vertical.insert P true) x) j).trans
        (congrArg (fun m => atLabel m x) (Line.Above.atEnd a true).symm))
  exact ⟨⟨S, o, d, k, top⟩, y, congrArg (Line.reindex · (Vertical.insert P false)) y⟩

end SquareKit.Cubical.SmoothModes.PathComposite
