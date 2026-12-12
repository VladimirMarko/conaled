import SquareKit.Internal.Cubical.SmoothEquivCorrection
import SquareKit.Internal.Cubical.SmoothPointLine

/-! Restrict both maps and both inverse homotopies through actual display squares. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.VerticalInverse
open CategoryTheory Limits IndexedTree
universe u
variable {A B W X Y V : Ordinary.{u}} {p : A ⟶ W} {q : B ⟶ W} {r : X ⟶ V} {s : Y ⟶ V}
    {a : X ⟶ A} {b : Y ⟶ B} {σ : V ⟶ W} (h : IsPullback a r p σ) (k : IsPullback b s q σ)
    {f : A ⟶ B} (v : VerticalInverse p q f)

include h in
theorem pull_line {u : A ⟶ A} {w : X ⟶ X} {L : Line A A}
    (g : L.Above p (Line.const p)) (l : L.atEnd false = u) (t : L.atEnd true = 𝟙 A)
    (i : w ≫ a = a ≫ u) (j : w ≫ r = r) :
    ∃ K : Line X X, K.post a = L.reindex a ∧ K.Above r (Line.const r) ∧
      K.atEnd false = w ∧ K.atEnd true = 𝟙 X := by
  obtain ⟨K, d, e⟩ := Line.pullback h (L.reindex a) (Line.const r) (by
    apply Line.ext
    intro Z I x z
    exact (g (atLabel a x) z).trans (congrArg (fun m => atLabel m x) h.w))
  have m (z) : K.atEnd z ≫ a = a ≫ L.atEnd z := congrArg (fun R => Line.atEnd R z) d
  have n (z) : K.atEnd z ≫ r = r := congrArg (fun R => Line.atEnd R z) e
  refine ⟨K, d, ?_, h.hom_ext ?_ ?_, h.hom_ext ?_ ?_⟩
  · intro Z I x z
    exact congrArg (fun R => Line.val R x z) e
  · rw [m, l, i]
  · rw [n, j]
  · rw [m, t, Category.comp_id, Category.id_comp]
  · rw [n, Category.id_comp]

structure Restricts {g : X ⟶ Y} (w : VerticalInverse r s g) (a : X ⟶ A) (b : Y ⟶ B) : Prop where
  forward : g ≫ b = a ≫ f
  backward : w.inv ≫ a = b ≫ v.inv
  left : w.left.post a = v.left.reindex a
  right : w.right.post b = v.right.reindex b

include h k in
theorem restrict_exists :
    ∃ (g : X ⟶ Y) (w : VerticalInverse r s g), Restricts v w a b := by
  have m : (a ≫ f) ≫ q = r ≫ σ := by rw [Category.assoc, v.over, h.w]
  have n : (b ≫ v.inv) ≫ p = s ≫ σ := by rw [Category.assoc, v.inv_over, k.w]
  let g := k.lift _ _ m
  let j := h.lift _ _ n
  have ga : g ≫ b = a ≫ f := k.lift_fst _ _ _
  have gs : g ≫ s = r := k.lift_snd _ _ _
  have jb : j ≫ a = b ≫ v.inv := h.lift_fst _ _ _
  have jr : j ≫ r = s := h.lift_snd _ _ _
  obtain ⟨L, l, d, d₀, d₁⟩ := pull_line h (w := g ≫ j) v.left_over v.left_start v.left_finish
    (by rw [Category.assoc, jb, ← Category.assoc, ga, Category.assoc]) (by rw [Category.assoc, jr, gs])
  obtain ⟨K, o, e, e₀, e₁⟩ := pull_line k (w := j ≫ g) v.right_over v.right_start v.right_finish
    (by rw [Category.assoc, ga, ← Category.assoc, jb, Category.assoc]) (by rw [Category.assoc, gs, jr])
  exact ⟨g, ⟨gs, j, jr, L, d, d₀, d₁, K, e, e₀, e₁⟩, ga, jb, l, o⟩
end SquareKit.Cubical.SmoothModes.VerticalInverse
