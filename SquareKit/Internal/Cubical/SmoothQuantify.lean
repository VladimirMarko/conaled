import SquareKit.Internal.Cubical.SmoothTiny
import SquareKit.Internal.Cubical.GlueFilling
import SquareKit.Internal.Cubical.SmoothPointComposition

/-! Universal quantification over a cubical interval in the mixed mode. -/
set_option warningAsError true
set_option autoImplicit false
namespace SquareKit.Cubical.SmoothModes.Interval
open CategoryTheory Presheaf Points SmoothPresentationSite
universe u
variable {P Q : Ordinary.{u}} (φ : times.obj P ⟶ δ faceContext)

def quantify : P ⟶ δ faceContext where
  app X := intervalAll (φ.app X)
  naturality X Y f := by
    have h : Cofibration.reindex (φ.app Y) (liftSub (interval (P.obj Y)) (P.map f)) = φ.app X :=
      (φ.naturality f).trans (Category.comp_id _)
    exact (intervalAll_reindex (φ.app Y) (P.map f)).symm.trans
      ((congrArg intervalAll h).trans (Category.comp_id _).symm)

theorem quantify_pre (σ : Q ⟶ P) :
    quantify (times.map σ ≫ φ) = σ ≫ quantify φ := by
  apply NatTrans.ext
  funext X
  exact intervalAll_reindex (φ.app X) (σ.app X)

theorem quantify_full (X : Siteᵒᵖ) (x : (P.obj X).Elements) :
    Cofibration.Full ((quantify φ).app X) x ↔
      ∀ {Y : Siteᵒᵖ} (f : X ⟶ Y) {y : (P.obj Y).Elements}
        (_k : (P.map f).mapElements.obj x ⟶ y) (r : (interval (P.obj Y)).obj y),
          Cofibration.Full (φ.app Y) (extendObj (interval (P.obj Y)) y r) := by
  constructor
  · intro h Y f y k r
    have u : (quantify φ).app X = Cofibration.reindex ((quantify φ).app Y) (P.map f) :=
      ((quantify φ).naturality f).symm
    rw [u] at h
    exact (intervalAll_spec (φ.app Y) ((P.map f).mapElements.obj x)).mp h k r
  · intro h
    apply (intervalAll_spec (φ.app X) x).mpr
    intro y k r
    apply h (𝟙 X) _ r
    rw [P.map_id]
    exact k

theorem constant {Γ : Context.{u}} (ψ : Cofibration (total (interval Γ))) :
    quantify (P := δ Γ) (constantMode.inverseImage.map ψ) = constantMode.inverseImage.map (intervalAll ψ) :=
  rfl

theorem point : (quantify φ).app here = intervalAll (φ.app here) := rfl
end SquareKit.Cubical.SmoothModes.Interval
