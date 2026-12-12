import SquareKit.Internal.Cubical.SmoothTreeChange

/-! Apply a map of labels defined only after pullback to a parameter.
The tree lift is unique over that parameter. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.SmoothModes.IndexedTree
open CategoryTheory Limits Opposite SmoothPresentationSite
universe u
variable {P Q W A B V : Ordinary.{u}} {p : P ⟶ W} {π : A ⟶ W} {τ : B ⟶ V}

def display (π : A ⟶ W) (p : P ⟶ W) := pullback.snd π p
abbrev label (π : A ⟶ W) (p : P ⟶ W) := pullback.fst π p

theorem display_square (π : A ⟶ W) (p : P ⟶ W) :
    IsPullback (label π p) (display π p) π p := IsPullback.of_hasPullback π p

def induced {q : P ⟶ V} {t : P ⟶ trees π} (ht : t ≫ baseMap π = p)
    {g : pullback π p ⟶ B} (hg : g ≫ τ = display π p ≫ q) : P ⟶ trees τ :=
  (mapTrees_pullback (display_square π p)).lift t (𝟙 P) (by rw [ht, Category.id_comp]) ≫
    mapTrees hg

theorem induced_over {q : P ⟶ V} {t : P ⟶ trees π} (ht : t ≫ baseMap π = p)
    {g : pullback π p ⟶ B} (hg : g ≫ τ = display π p ≫ q) :
    induced ht hg ≫ baseMap τ = q := by
  unfold induced
  rw [Category.assoc, mapTrees_base, ← Category.assoc, IsPullback.lift_snd, Category.id_comp]

theorem induced_id {t : P ⟶ trees π} (ht : t ≫ baseMap π = p) :
    induced ht (display_square π p).w = t :=
  (mapTrees_pullback (display_square π p)).lift_fst _ _ _

theorem mapTrees_congr {π : A ⟶ W} {τ : B ⟶ V}
    {α β : A ⟶ B} {σ δ : W ⟶ V} {e : α ≫ τ = π ≫ σ} {e' : β ≫ τ = π ≫ δ}
    (h : α = β) (k : σ = δ) : mapTrees e = mapTrees e' := by
  subst β δ
  rfl

def changeDisplay (π : A ⟶ W) (p : P ⟶ W) (σ : Q ⟶ P) :
    pullback π (σ ≫ p) ⟶ pullback π p :=
  (display_square π p).lift (label π (σ ≫ p)) (display π (σ ≫ p) ≫ σ)
    (by rw [(display_square π (σ ≫ p)).w, Category.assoc])

theorem changeDisplay_label (π : A ⟶ W) (p : P ⟶ W) (σ : Q ⟶ P) :
    changeDisplay π p σ ≫ label π p = label π (σ ≫ p) :=
  (display_square π p).lift_fst _ _ _

theorem changeDisplay_base (π : A ⟶ W) (p : P ⟶ W) (σ : Q ⟶ P) :
    changeDisplay π p σ ≫ display π p = display π (σ ≫ p) ≫ σ :=
  (display_square π p).lift_snd _ _ _

theorem induced_restrict {q : P ⟶ V} {t : P ⟶ trees π} (ht : t ≫ baseMap π = p)
    {g : pullback π p ⟶ B} (hg : g ≫ τ = display π p ≫ q) (σ : Q ⟶ P) :
    σ ≫ induced ht hg = induced (show (σ ≫ t) ≫ baseMap π = σ ≫ p by rw [Category.assoc, ht])
      (show (changeDisplay π p σ ≫ g) ≫ τ = display π (σ ≫ p) ≫ (σ ≫ q) by
        rw [Category.assoc, hg, ← Category.assoc, changeDisplay_base, Category.assoc]) := by
  let H := mapTrees_pullback (display_square π p)
  let K := mapTrees_pullback (display_square π (σ ≫ p))
  let a := H.lift t (𝟙 P) (by rw [ht, Category.id_comp])
  let b := K.lift (σ ≫ t) (𝟙 Q) (by rw [Category.assoc, ht, Category.id_comp])
  have aux : σ ≫ a = b ≫ mapTrees (changeDisplay_base π p σ) := by
    apply H.hom_ext
    · unfold a b
      rw [Category.assoc, IsPullback.lift_fst, Category.assoc, ← mapTrees_comp]
      have h := mapTrees_congr (e' := (display_square π (σ ≫ p)).w)
        (e := show (changeDisplay π p σ ≫ label π p) ≫ π = display π (σ ≫ p) ≫ (σ ≫ p) by
          rw [changeDisplay_label, (display_square π (σ ≫ p)).w]) (changeDisplay_label π p σ) rfl
      rw [h, IsPullback.lift_fst]
    · unfold a b
      rw [Category.assoc, IsPullback.lift_snd, Category.assoc, mapTrees_base,
        ← Category.assoc, IsPullback.lift_snd, Category.id_comp, Category.comp_id]
  unfold induced
  rw [← Category.assoc, aux, Category.assoc, ← mapTrees_comp]

end SquareKit.Cubical.SmoothModes.IndexedTree
