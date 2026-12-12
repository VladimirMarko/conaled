import SquareKit.Internal.Cubical.SmoothFiberChange
import SquareKit.Internal.Cubical.SmoothEquivalenceSpace

/-! A vertical inverse for a reindexed function yields internal evidence
over that parameter of the original function family. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.VerticalInverse
open CategoryTheory Limits IndexedTree DisplayedFiber
universe u
variable {W V T A B C : Ordinary.{u}} {a : A ⟶ W} {t : T ⟶ W} {e : T ⟶ A}
    {b : B ⟶ V} {s : C ⟶ V} {f : C ⟶ B}
    {m : T ⟶ C} {n : A ⟶ B} {i : W ⟶ V}
    (l : IsPullback m t s i) (r : IsPullback n a b i)
    (k : e ≫ n = m ≫ f) (v : VerticalInverse t a e)
    {F : Composition a} {G : Composition t} (hF : F.Lawful) (hG : G.Lawful)

include l r k hF hG in
theorem relative (g : f ≫ b = s) :
    ∃ (z : W ⟶ proofs b (target g)) (w : z ≫ isEquiv b (target g) = i),
      let d := centerAt r (target g) z w
      d ≫ source g = v.inv ≫ m ∧ d ≫ target g = n ∧
        (family g).line d = v.right.post n := by
  obtain ⟨j, hj, u, o⟩ := DisplayedFiber.change l r k v.over g
  obtain ⟨c, x, y, p⟩ := v.fiber_center
  obtain ⟨K, h, s, t⟩ := contract v.over (v.lawful hF hG) y
  obtain ⟨z, w, bz⟩ := package r hj y K h s t
  refine ⟨z, w, ?_⟩
  simp only [bz]
  refine ⟨by rw [Category.assoc, u, ← Category.assoc, x],
    by rw [Category.assoc, hj.w, ← Category.assoc, y, Category.id_comp], ?_⟩
  rw [Vertical.Along.line_pre, o, ← p]
  rfl
end SquareKit.Cubical.SmoothModes.VerticalInverse
