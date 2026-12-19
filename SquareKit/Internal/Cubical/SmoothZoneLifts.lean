import SquareKit.Internal.Cubical.SmoothZoneChange
import SquareKit.Internal.Cubical.SmoothCrispArgument

/-! Lifting a substitution gives cartesian squares for the new
declaration. In the crisp case this includes the ordinary context. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf
universe u
namespace Zones
variable {Γ Δ Θ : Zones.{u}}

variable {E U : Ordinary.{u}} (p : E ⟶ U) (a : δ Γ.points ⟶ U)
variable (σ : Change Δ Γ) (b : Γ.total ⟶ U)

theorem liftC_square :
    IsPullback (liftC p a σ).crisp (dropC p (pullC a σ)).crisp (dropC p a).crisp σ.crisp := by
  have k := IsPullback.of_hasPullback (p.app here) (a.app here)
  have d : (liftC p a σ).crisp ≫ (dropC p a).crisp =
      (dropC p (pullC a σ)).crisp ≫ σ.crisp := pullback.lift_snd _ _ _
  have j : (liftC p a σ).crisp ≫ entry p a = entry p (pullC a σ) := by
    refine (pullback.lift_fst _ _ _).trans ?_
    have r := constantMode.adjunction.right_triangle_components E
    erw [constant_unit, Category.id_comp] at r
    change entry p (pullC a σ) ≫ (Flat.eval E).app here = _
    exact (congrArg (entry p (pullC a σ) ≫ ·) r).trans (Category.comp_id _)
  exact IsPullback.of_right (by rw [j]; exact IsPullback.of_hasPullback _ _) d k

theorem liftO_square :
    IsPullback (liftO p σ b).ordinary (dropO p (pullO σ b)).ordinary (dropO p b).ordinary σ.ordinary := by
  have d : (liftO p σ b).ordinary ≫ (dropO p b).ordinary =
      (dropO p (pullO σ b)).ordinary ≫ σ.ordinary := pullback.lift_snd _ _ _
  have j : (liftO p σ b).ordinary ≫ headO p b = headO p (pullO σ b) := pullback.lift_fst _ _ _
  exact IsPullback.of_right (by rw [j]; exact IsPullback.of_hasPullback _ _) d
    (show IsPullback (headO p b) (dropO p b).ordinary p b from IsPullback.of_hasPullback _ _)
theorem extendC_square :
    IsPullback (dropC p a).ordinary (extendC p a).base Γ.base (delta (dropC p a).crisp) :=
  IsPullback.of_hasPullback _ _

theorem liftC_ordinary :
    IsPullback (liftC p a σ).ordinary (dropC p (pullC a σ)).ordinary (dropC p a).ordinary σ.ordinary := by
  have d : (liftC p a σ).ordinary ≫ (dropC p a).ordinary =
      (dropC p (pullC a σ)).ordinary ≫ σ.ordinary := pullback.lift_fst _ _ _
  refine IsPullback.of_right ?_ d (extendC_square p a).flip
  rw [(liftC p a σ).over, σ.over]
  exact (extendC_square p (pullC a σ)).flip.paste_horiz
    (constant_square (liftC_square p a σ))

variable {c : Δ.total ⟶ U} (q : c = σ.ordinary ≫ b)

include q in
theorem changeO :
    ∃ l : Change (extendO p c) (extendO p b),
      l.thenMap (dropO p b) = (dropO p c).thenMap σ ∧
      l.ordinary ≫ headO p b = headO p c ∧
      IsPullback l.ordinary (dropO p c).ordinary (dropO p b).ordinary σ.ordinary := by
  subst c
  exact ⟨liftO p σ b, liftO_drop p σ b, liftO_head p σ b, liftO_square p σ b⟩

end Zones
end SquareKit.Cubical.SmoothModes.Crisp
