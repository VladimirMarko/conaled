import SquareKit.Internal.GeometricMixedChange
import Mathlib.CategoryTheory.Adjunction.Mates

/-! Substitution for the direct images on slices. Conjugate the
commuting square for composition of display maps. This also specifies
the comparison on every generalized element by transposition. -/
noncomputable section
set_option autoImplicit false
namespace SquareKit.Internal.GeometricMorphism
open CategoryTheory CategoryTheory.Limits
universe v₁ v₂ u₁ u₂
variable {F : Type u₁} {B : Type u₂} [Category.{v₁} F] [Category.{v₂} B]
variable (h : GeometricMorphism F B) {X Y : B} (σ : X ⟶ Y)

private theorem conjugate_transpose {L M : B ⥤ F} {R S : F ⥤ B}
    (a : L ⊣ R) (b : M ⊣ S) (α : M ⟶ L) {A : B} {Z : F} (f : L.obj A ⟶ Z) :
    a.homEquiv A Z f ≫ (conjugateEquiv a b α).app Z =
      b.homEquiv A Z (α.app A ≫ f) := by
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Category.assoc,
    NatTrans.naturality, ← Category.assoc, unit_conjugateEquiv, Category.assoc, Functor.map_comp]

/-- Applying the functor to a composite display map preserves its domain. -/
def mapPost : Over.map σ ⋙ Over.post h.inverseImage ≅
    Over.post h.inverseImage ⋙ Over.map (h.inverseImage.map σ) :=
  NatIso.ofComponents (fun Z => Over.isoMk (Iso.refl _) (by simp)) (by
    intro A B f
    ext
    simp)

variable [HasPullbacks F] [HasPullbacks B]

/-- Substitution commutes with the dependent right adjoint. -/
def directChange : (h.onSlices Y).directImage ⋙ Over.pullback σ ≅
    Over.pullback (h.inverseImage.map σ) ⋙ (h.onSlices X).directImage :=
  conjugateIsoEquiv
    ((Over.mapPullbackAdj σ).comp (h.onSlices Y).adjunction)
    ((h.onSlices X).adjunction.comp (Over.mapPullbackAdj (h.inverseImage.map σ)))
    (h.mapPost σ).symm

/-- Transposing a map and then changing base agrees with changing its
domain by the commuting square and transposing there. -/
theorem directChange_transpose (A : Over X) (Z : Over (h.inverseImage.obj Y))
    (f : (Over.post h.inverseImage).obj ((Over.map σ).obj A) ⟶ Z) :
    let a := (Over.mapPullbackAdj σ).comp (h.onSlices Y).adjunction
    let b := (h.onSlices X).adjunction.comp (Over.mapPullbackAdj (h.inverseImage.map σ))
    a.homEquiv A Z f ≫ (h.directChange σ).hom.app Z =
      b.homEquiv A Z ((h.mapPost σ).inv.app A ≫ f) := by
  intros a b
  exact conjugate_transpose a b (h.mapPost σ).inv f

end SquareKit.Internal.GeometricMorphism
