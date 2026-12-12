import SquareKit.Internal.Cubical.SmoothComposition
import SquareKit.Internal.Cubical.SmoothTreeDisplay

/-! Lift transport to trees by applying it to the generic input label.
The full-face equation follows from the identity action on labels. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits Opposite SmoothPresentationSite IndexedTree
universe u
variable {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ}
variable {A P Q R W : Ordinary.{u}}
namespace Transport
variable {π : A ⟶ W} (F : Transport π) (hF : F.Lawful)
  (L : Line P W) (φ : Extent P) (h : L.Fixed φ)

def generic (h : L.Fixed φ) : pullback π (L.atEnd false) ⟶ A :=
  F.go (L.reindex (display π _)) (φ.reindex (display π _)) (h.reindex _)
    (label π _) (display_square π _).w

theorem generic_over (hF : F.Lawful) :
    F.generic L φ h ≫ π = display π (L.atEnd false) ≫ L.atEnd true :=
  hF.over _ _ _ _ _

def onTrees (hF : F.Lawful) : Transport (baseMap π) where
  go L φ h _ ht := induced ht (generic_over F L φ h hF)

theorem generic_restrict (hF : F.Lawful) (σ : Q ⟶ P) :
    changeDisplay π (L.atEnd false) σ ≫ F.generic L φ h =
      F.generic (L.reindex σ) (φ.reindex σ) (h.reindex σ) := by
  have eq : ∀ {R : Ordinary.{u}} {f g : R ⟶ P} {a b : R ⟶ A}
      {ha : a ≫ π = (L.reindex f).atEnd false} {hb : b ≫ π = (L.reindex g).atEnd false},
      f = g → a = b →
      F.go (L.reindex f) (φ.reindex f) (h.reindex f) a ha =
      F.go (L.reindex g) (φ.reindex g) (h.reindex g) b hb := by
    intro R f g a b ha hb e d
    subst g b
    rfl
  refine (hF.uniform (L.reindex (display π (L.atEnd false))) (φ.reindex (display π _))
    (h.reindex _) _ (display_square π _).w (changeDisplay π _ σ)).trans ?_
  exact eq (ha := by rw [Category.assoc, (display_square π _).w, ← Category.assoc]; rfl)
    (hb := (display_square π _).w) (changeDisplay_base π _ σ) (changeDisplay_label π _ σ)

theorem onTrees_lawful (hF : F.Lawful) : (F.onTrees hF).Lawful where
  over L φ h _ ha := induced_over ha (generic_over F L φ h hF)
  full L φ h t ht hf := by
    have same : L.atEnd true = L.atEnd false := by
      apply NatTrans.ext
      funext X
      apply NatTrans.ext
      funext I
      apply ConcreteCategory.hom_ext
      intro x
      exact h x (hf x) _
    have eg : F.generic L φ h = label π (L.atEnd false) :=
      hF.full _ _ _ _ _ (fun x => hf (atLabel (display π (L.atEnd false)) x))
    unfold onTrees
    dsimp only
    unfold induced
    rw [mapTrees_congr (e' := (display_square π _).w) eg same, IsPullback.lift_fst]
  uniform L φ h a ha σ := by
    change σ ≫ induced ha (generic_over F L φ h hF) = _
    rw [induced_restrict]
    unfold onTrees
    dsimp only
    unfold induced
    congr 1
    exact mapTrees_congr (generic_restrict F L φ h hF σ) rfl

end Transport

end SquareKit.Cubical.SmoothModes
