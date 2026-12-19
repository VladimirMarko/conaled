import SquareKit.Internal.Cubical.SmoothUnivalence
import SquareKit.Internal.Cubical.SmoothFlat

/-! Evaluation at a free crisp function on given cartesian presentations. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.FunctionGraph
open CategoryTheory Limits IndexedTree Points StageFilling Mixed Flat SectionSpace
universe u
variable {K L : Presheaf.Context.{u}} {A B : Ordinary.{u}} {p : A ⟶ δ K} {q : B ⟶ δ K}

abbrev crispBase (p : A ⟶ δ K) (q : B ⟶ δ K) : (functions p q).obj here ⟶ K :=
  (base p q).app here

variable {X Y : Ordinary.{u}} {r : X ⟶ δ ((functions p q).obj here)}
    {b : Y ⟶ δ ((functions p q).obj here)} {i : X ⟶ A} {j : Y ⟶ B}
    (l : IsPullback i r p (delta (crispBase p q))) (m : IsPullback j b q (delta (crispBase p q)))

def generic :=
  m.lift (atSquare l.flip (i := p) (q := q) (Flat.eval _) (Flat.eval_over _)) r
    ((atSquare_over _ _ _).trans l.w)

theorem generic_over : generic l m ≫ b = r := m.lift_snd _ _ _

theorem generic_eval : generic l m ≫ j =
    atSquare l.flip (i := p) (q := q) (Flat.eval _) (Flat.eval_over _) := m.lift_fst _ _ _

variable {σ : L ⟶ K} {z : δ L ⟶ functions p q} (e : z ≫ base p q = delta σ)
    {U V : Ordinary.{u}} {a : U ⟶ δ L} {d : V ⟶ δ L}
    {α : U ⟶ A} {β : V ⟶ B} {c : U ⟶ V}
    (p₀ : IsPullback α a p (delta σ)) (q₀ : IsPullback β d q (delta σ))
    (o : c ≫ d = a) (w : c ≫ β = atSquare p₀.flip (i := p) (q := q) z e)

include o w q₀ in
theorem generic_square :
    ∃ (x : U ⟶ X) (y : V ⟶ Y), IsPullback x a r (delta (z.app here)) ∧
      IsPullback y d b (delta (z.app here)) ∧ x ≫ i = α ∧ y ≫ j = β ∧ c ≫ y = x ≫ generic l m := by
  have eq : delta (z.app here) ≫ delta (crispBase p q) = delta σ :=
    congrArg delta (NatTrans.congr_app e here)
  obtain ⟨x, u, s⟩ := Witness.factor p₀ l eq
  obtain ⟨y, v, t⟩ := Witness.factor q₀ m eq
  refine ⟨x, y, u, v, s, t, m.hom_ext ?_ ?_⟩
  · rw [Category.assoc, t, w, Category.assoc, generic_eval]
    have h := atSquare_pre l.flip p₀.flip (delta (z.app here)) x eq u.w s
      (i := p) (q := q) (Flat.eval _) (Flat.eval_over _)
    exact (atSquare_congr p₀.flip p₀.flip e _ rfl (Flat.raw_eval z).symm).trans h
  · calc
      (c ≫ y) ≫ b = c ≫ d ≫ delta (z.app here) :=
        (Category.assoc c y b).trans (congrArg (c ≫ ·) v.w)
      _ = a ≫ delta (z.app here) := (Category.assoc c d _).symm.trans (congrArg (· ≫ _) o)
      _ = x ≫ r := u.w.symm
      _ = (x ≫ generic l m) ≫ b :=
        ((Category.assoc x _ b).trans (congrArg (x ≫ ·) (generic_over l m))).symm

end SquareKit.Cubical.SmoothModes.FunctionGraph
