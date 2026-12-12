import SquareKit.Internal.Cubical.SmoothAlongPull
import SquareKit.Internal.Cubical.SmoothDisplayedFiber

/-! Homotopy fibers reindex by pulling back their inputs and vertical paths. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.DisplayedFiber
open CategoryTheory Limits IndexedTree
universe u
variable {W V T A B C : Ordinary.{u}} {a : A ⟶ W} {t : T ⟶ W} {e : T ⟶ A}
    {b : B ⟶ V} {s : C ⟶ V} {f : C ⟶ B}
    {m : T ⟶ C} {n : A ⟶ B} {i : W ⟶ V}
    (l : IsPullback m t s i) (r : IsPullback n a b i)
    (k : e ≫ n = m ≫ f)

include l r k in
theorem change (h : e ≫ a = t) (g : f ≫ b = s) :
    ∃ z : total h ⟶ total g, IsPullback z (target h) (target g) n ∧
      z ≫ source g = source h ≫ m ∧ (family g).line z = (witness h).post n := by
  let u := pullback.map t a s b m n i l.w.symm r.w.symm
  have x : u ≫ pullback.fst _ _ = pullback.fst _ _ ≫ m := by simp [u]
  have y : u ≫ pullback.snd _ _ = pullback.snd _ _ ≫ n := by simp [u]
  have w : IsPullback u (pullback.snd t a) (pullback.snd s b) n := by
    apply IsPullback.of_right _ y (IsPullback.of_hasPullback s b)
    rw [x, r.w]
    exact (IsPullback.of_hasPullback t a).paste_horiz l
  obtain ⟨z, v, d⟩ := (family h).change (family g) r (i := u) (by
    intro j
    cases j
    · change (pullback.fst _ _ ≫ e) ≫ n = u ≫ pullback.fst _ _ ≫ f
      rw [Category.assoc, k, ← Category.assoc u, x, Category.assoc]
    · exact y.symm)
  exact ⟨z, v.paste_vert w,
    by rw [source, source, ← Category.assoc, v.w, Category.assoc, x, Category.assoc], d⟩
end SquareKit.Cubical.SmoothModes.DisplayedFiber
