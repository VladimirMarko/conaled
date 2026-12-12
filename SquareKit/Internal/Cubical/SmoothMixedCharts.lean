import SquareKit.Internal.RepresentableCharts
import SquareKit.Internal.Cubical.SmoothRaiseChange
import SquareKit.Internal.Cubical.SmoothMixedDecoding

/-! Pull back the chosen operations to a raised small context and lower
them there. Their strict restriction laws yield filled and local codes. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Mixed
open CategoryTheory Limits Opposite SmoothPresentationSite RepresentableClassification
open SplitPresheaf PresheafFamily.Projection
universe u
abbrev Large := Base.{u+1}
variable {Γ Δ : Base.{u}} {Ξ Ω : Large.{u}}
open Charts
variable (U : FamilyOn Ξ) (σ : raisedContext Γ ⟶ Ξ)
abbrev bigDisplay := display (U ⋙ uliftFunctor.{u+1,u})

abbrev compare := (decodedIso (U := σ.mapElements ⋙ U) (Iso.refl _)).hom ≫
  lift (U ⋙ uliftFunctor.{u+1,u}) σ

theorem compare_square :
    IsPullback (presentation.functor.map (compare U σ))
      (raise.{u,u+1}.map (display (restrict U σ))) (bigDisplay U) (presentation.functor.map σ) := by
  have h := (decoded_square (U := σ.mapElements ⋙ U) (Iso.refl _)).paste_horiz
    (extension_pullback (U ⋙ uliftFunctor.{u+1,u}) σ)
  rw [Category.id_comp] at h
  exact h.map _

theorem compare_pre (τ : Δ ⟶ Γ) :
    raisedSub (lift (restrict U σ) τ) ≫ compare U σ = compare U (raisedSub τ ≫ σ) := rfl

open IndexedTree
structure FilledOn (Ξ : Large.{u}) where
  family : FamilyOn Ξ
  comp : Composition (bigDisplay family)
  lawful : comp.Lawful

structure LocalOn (Ξ : Large.{u}) extends FilledOn Ξ where
  patch : Patching (Projection.ofMap (bigDisplay family))

def FilledOn.view (D : FilledOn Ξ) (σ : raisedContext Γ ⟶ Ξ) : Filled Γ where
  family := restrict D.family σ
  comp := (Composition.pull D.lawful (compare_square D.family σ)).lower
  lawful := Composition.lower_lawful (Composition.pull_lawful D.lawful (compare_square D.family σ))

def LocalOn.view (D : LocalOn Ξ) (σ : raisedContext Γ ⟶ Ξ) : Local Γ where
  toFilled := D.toFilledOn.view σ
  patch := (D.patch.pull (compare_square D.family σ)).lower

theorem FilledOn.comp_pre (D : FilledOn Ξ) (σ : raisedContext Γ ⟶ Ξ) (τ : Δ ⟶ Γ) :
    ((D.view σ).reindex τ).comp = (D.view (raisedSub τ ≫ σ)).comp := by
  exact (Composition.lower_pull (square _ τ)
    (Composition.pull_lawful D.lawful (compare_square D.family σ))).symm.trans
    (congrArg Composition.lower (Composition.pull_paste D.lawful (compare_square D.family σ)
      (raise_square (square _ τ))))

theorem FilledOn.view_pre (D : FilledOn Ξ) (σ : raisedContext Γ ⟶ Ξ) (τ : Δ ⟶ Γ) :
    (D.view σ).reindex τ = D.view (raisedSub τ ≫ σ) :=
  Filled.eq_of_comp (D.comp_pre σ τ)

theorem LocalOn.view_pre (D : LocalOn Ξ) (σ : raisedContext Γ ⟶ Ξ) (τ : Δ ⟶ Γ) :
    (D.view σ).reindex τ = D.view (raisedSub τ ≫ σ) := by
  apply Local.eq_of_operations
  · exact D.toFilledOn.comp_pre σ τ
  · exact (Patching.lower_pull (square _ τ)
      (D.patch.pull (compare_square D.family σ))).symm.trans
      (congrArg Patching.lower (D.patch.pull_paste (compare_square D.family σ)
        (raise_square (square _ τ))))

def FilledOn.code (D : FilledOn Ξ) : Ξ ⟶ filledSystem.{u}.codes :=
  Charts.name (S := filledSystem) D.view D.view_pre

theorem FilledOn.code_pre (D : FilledOn Ξ) (s : raisedContext Γ ⟶ Ξ) :
    s ≫ D.code = filledSystem.code (D.view s) :=
  name_pre s (S := filledSystem) D.view D.view_pre

def FilledOn.recovery (D : FilledOn Ξ) : D.code.mapElements ⋙ filledDecode ≅ D.family :=
  chartRecovery D.family

def LocalOn.code (D : LocalOn Ξ) : Ξ ⟶ localSystem.{u}.codes :=
  Charts.name (S := localSystem) D.view D.view_pre

theorem LocalOn.code_pre (D : LocalOn Ξ) (s : raisedContext Γ ⟶ Ξ) :
    s ≫ D.code = localSystem.code (D.view s) :=
  name_pre s (S := localSystem) D.view D.view_pre

def LocalOn.recovery (D : LocalOn Ξ) : D.code.mapElements ⋙ localDecode ≅ D.family :=
  chartRecovery D.family

end SquareKit.Cubical.SmoothModes.Mixed
