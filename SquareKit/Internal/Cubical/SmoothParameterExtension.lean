import SquareKit.Internal.Cubical.SmoothVerticalExtension

/-! Extend sections and paths after changing the base, allowing
any presentation of the two pullbacks. -/
noncomputable section
set_option warningAsError true
set_option autoImplicit false
namespace SquareKit.Cubical.SmoothModes.IndexedTree
open CategoryTheory Limits
universe u
variable {A W P D T M : Ordinary.{u}} {π : A ⟶ W} {σ : P ⟶ W}
    {α : D ⟶ A} {β : T ⟶ trees π} {p : D ⟶ P} {t : T ⟶ P} {i : D ⟶ T}
    (a : IsPullback α p π σ) (b : IsPullback β t (baseMap π) σ)
    (e : i ≫ β = α ≫ includeLeaf π) (d : i ≫ t = p)

include a b e d in
theorem parameter_leaf :
    i ≫ (b.isoIsPullback _ _ (mapTrees_pullback a)).hom = includeLeaf p := by
  apply (mapTrees_pullback a).hom_ext
  · rw [Category.assoc, IsPullback.isoIsPullback_hom_fst, mapTrees_leaf, e]
  · rw [Category.assoc, IsPullback.isoIsPullback_hom_snd, leaf_over, d]

variable {q : M ⟶ T} (R : Patching (Projection.ofMap q)) {F : Composition q} (hF : F.Lawful)

include a b e d R hF in
theorem parameter_section (x : D ⟶ M) (h : x ≫ q = i) :
    ∃ y : T ⟶ M, i ≫ y = x ∧ y ≫ q = 𝟙 T := by
  let j := b.isoIsPullback _ _ (mapTrees_pullback a)
  have sq : IsPullback (𝟙 M) (q ≫ j.hom) q j.inv := IsPullback.of_horiz_isIso ⟨by simp⟩
  have v : i ≫ j.hom = includeLeaf p := parameter_leaf a b e d
  have k : x ≫ q ≫ j.hom = includeLeaf p := by rw [← Category.assoc, h, v]
  let H := R.pull sq
  have G := Composition.pull_lawful hF sq
  refine ⟨j.hom ≫ extendLocal H G x k, ?_, ?_⟩
  · rw [← Category.assoc, v, extendLocal_leaf]
  · apply (cancel_mono j.hom).mp
    rw [Category.assoc, Category.assoc, extendLocal_section, Category.comp_id, Category.id_comp]

include a b e d R hF in
theorem parameter_line {ends : Bool → (T ⟶ M)} (hs : ∀ c, ends c ≫ q = 𝟙 T)
    (L : Line D M) (h : L.Above q (Line.const i)) (k : ∀ c, L.atEnd c = i ≫ ends c) :
    ∃ K : Line T M, K.Above q (Line.const (𝟙 T)) ∧ (∀ c, K.atEnd c = ends c) ∧ K.reindex i = L :=
  Vertical.extend_line (parameter_section a b e d
    (Vertical.patching R hs (Composition.homogeneous_lawful hF)) (Vertical.compose_lawful hs hF)) L h k
end SquareKit.Cubical.SmoothModes.IndexedTree
