import SquareKit.Internal.Cubical.SmoothNaturalChange

/-! Restrict the specified inverse of a map and that of its Flat
image. Both maps of the second inverse remain the mapped originals. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Flat
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf
universe u
variable {K L : Context.{u+1}} {A B X Y : Ordinary.{u+1}}
    {p : A ⟶ δ K} {q : B ⟶ δ K} {r : X ⟶ δ L} {t : Y ⟶ δ L}
    {i : X ⟶ A} {j : Y ⟶ B} {σ : L ⟶ K}
    (h : IsPullback i r p (delta σ)) (k : IsPullback j t q (delta σ))
    {f : A ⟶ B} {g : X ⟶ Y}

include h k in
theorem mapped_change (a : f ≫ q = p) (b : g ≫ t = r) (e : g ≫ j = i ≫ f) :
    mapped b ≫ change k = change h ≫ mapped a :=
  onMap_commute (s := 𝟙 _) (u := 𝟙 _) (b.trans (Category.comp_id _).symm)
    (a.trans (Category.comp_id _).symm) h.w k.w ((Category.id_comp _).trans (Category.comp_id _).symm) e

variable (V : VerticalInverse p q f)
    (W : VerticalInverse (display p) (display q) (mapped V.over))
    (w : W.inv = mapped V.inv_over)

include h k w in
theorem mapped_restrict :
    ∃ (g : X ⟶ Y) (U : VerticalInverse r t g)
      (T : VerticalInverse (display r) (display t) (mapped U.over)),
      V.Restricts U i j ∧ W.Restricts T (change h) (change k) ∧ T.inv = mapped U.inv_over := by
  obtain ⟨g, U, a⟩ := VerticalInverse.restrict_exists h k V
  obtain ⟨m, T, b⟩ := VerticalInverse.restrict_exists (square h) (square k) W
  have e : m = mapped U.over := (square k).hom_ext
    (b.forward.trans (mapped_change h k V.over U.over a.forward).symm)
    (T.over.trans (mapped_over U.over).symm)
  subst m
  refine ⟨g, U, T, a, b, (square h).hom_ext ?_ (T.inv_over.trans (mapped_over U.inv_over).symm)⟩
  rw [b.backward, w, mapped_change k h V.inv_over U.inv_over a.backward]

end SquareKit.Cubical.SmoothModes.Flat
