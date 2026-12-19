import SquareKit.Internal.Cubical.SmoothZones

/-! Pairing commutes with arbitrary changes of the two zones.
For lifted substitutions, projection and the new variable determine
both coordinates. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf
universe u
namespace Zones
variable {Γ Δ Θ : Zones.{u}}

variable {E U : Ordinary.{u}} (p : E ⟶ U) (a : δ Γ.points ⟶ U)
variable (σ : Change Δ Γ) (x : δ Δ.points ⟶ E) (h : x ≫ p = delta σ.crisp ≫ a)
variable (τ : Change Θ Δ)

include h in
theorem preC_over : (delta τ.crisp ≫ x) ≫ p = delta (τ.thenMap σ).crisp ≫ a := by
  rw [Category.assoc, h, ← Category.assoc]; rfl

theorem preC :
    τ.thenMap (pairC p a σ x h) =
      pairC p a (τ.thenMap σ) _ (preC_over p a σ x h τ) := by
  apply extC
  · rw [Change.paste, pairC_drop, pairC_drop]
  · rw [pairC_head]
    exact (Category.assoc _ _ _).trans (congrArg (delta τ.crisp ≫ ·) (pairC_head p a σ x h))

variable (b : Γ.total ⟶ U) (v : Δ.total ⟶ E) (e : v ≫ p = σ.ordinary ≫ b)

include e in
theorem preO_over : (τ.ordinary ≫ v) ≫ p = (τ.thenMap σ).ordinary ≫ b := by
  rw [Category.assoc, e, ← Category.assoc]; rfl

theorem preO :
    τ.thenMap (pairO p σ b v e) =
      pairO p (τ.thenMap σ) b _ (preO_over p σ τ b v e) := by
  apply extO
  · rw [Change.paste, pairO_drop, pairO_drop]
  · rw [pairO_head]
    exact (Category.assoc _ _ _).trans (congrArg (τ.ordinary ≫ ·) (pairO_head p σ b v e))

abbrev pullC := delta σ.crisp ≫ a
abbrev pullO := σ.ordinary ≫ b

theorem liftC_over :
    headC p (pullC a σ) ≫ p =
      delta ((dropC p (pullC a σ)).thenMap σ).crisp ≫ a :=
  (headC_over p _).trans (Category.assoc _ _ _).symm

def liftC : Change (extendC p (pullC a σ)) (extendC p a) :=
  pairC p a _ _ (liftC_over p a σ)

theorem liftO_over :
    headO p (pullO σ b) ≫ p =
      ((dropO p (pullO σ b)).thenMap σ).ordinary ≫ b :=
  (headO_over p _).trans (Category.assoc _ _ _).symm

def liftO : Change (extendO p (pullO σ b)) (extendO p b) :=
  pairO p _ b _ (liftO_over p σ b)

theorem liftC_drop :
    (liftC p a σ).thenMap (dropC p a) = (dropC p (pullC a σ)).thenMap σ :=
  pairC_drop _ _ _ _ _

theorem liftO_drop :
    (liftO p σ b).thenMap (dropO p b) = (dropO p (pullO σ b)).thenMap σ :=
  pairO_drop _ _ _ _ _

theorem liftC_head :
    delta (liftC p a σ).crisp ≫ headC p a = headC p (pullC a σ) :=
  pairC_head _ _ _ _ _

theorem liftO_head :
    (liftO p σ b).ordinary ≫ headO p b = headO p (pullO σ b) :=
  pairO_head _ _ _ _ _

end Zones
end SquareKit.Cubical.SmoothModes.Crisp
