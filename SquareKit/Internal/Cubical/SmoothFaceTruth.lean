import SquareKit.Internal.Cubical.SmoothModeFaces
import SquareKit.Internal.Cubical.SmoothGenericBox

/-! The truth pullback is the actual domain on which filling agrees with a tube. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical
open CategoryTheory Limits Presheaf
universe u

theorem Presheaf.restrict_truth {Γ : Context.{u}} (φ : Cofibration Γ) :
    IsPullback (terminalSub (restrictContext φ)) (restrictInclusion φ)
      (Cofibration.top Presheaf.terminal) φ := by
  apply IsPullback.of_forall_isPullback_app
  intro I
  rw [Types.isPullback_iff]
  refine ⟨?_, fun _ _ h => Subtype.ext h.2, ?_⟩
  · apply ConcreteCategory.hom_ext
    intro x
    exact congrArg ULift.up ((Face.full_iff_top _).mp x.property).symm
  · intro x y h
    exact ⟨⟨y, (Face.full_iff_top _).mpr (congrArg ULift.down h.symm)⟩,
      rfl, rfl⟩

namespace SmoothModes.Extent
open IndexedTree Points
variable {P Q : Ordinary.{u}}

def classify (φ : Extent P) : P ⟶ δ faceContext where
  app := Box.stageFace φ
  naturality _ _ f := (Box.stageFace_along φ f).symm

def fromMap (f : P ⟶ δ faceContext) : Extent P where
  val {X I} x := ((f.app X).app I x).down
  natural {X Y I J} x g k := by
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality g) I) x
    have h : (f.app Y).app I ((P.map g).app I x) = (f.app X).app I x := e
    rw [← h]
    exact congrArg ULift.down ((f.app Y).naturality_apply k _).symm

def classifier : Extent P ≃ (P ⟶ δ faceContext) where
  toFun := classify
  invFun := fromMap
  left_inv _ := rfl
  right_inv _ := rfl

theorem classify_pre (φ : Extent P) (s : Q ⟶ P) :
    (φ.reindex s).classify = s ≫ φ.classify := rfl

theorem truth (φ : Extent P) :
    IsPullback (toUnit φ.part) φ.incl
      (constantMode.inverseImage.map (Cofibration.top Presheaf.terminal)) φ.classify :=
  IsPullback.of_forall_isPullback_app fun X => IsPullback.of_forall_isPullback_app fun I =>
    (restrict_truth (Box.stageFace φ X)).app I
end SmoothModes.Extent
end SquareKit.Cubical
