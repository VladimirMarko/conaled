import SquareKit.SmoothGroupoidBundlePrincipality
import Examples.SmoothEtaleBundleRealization

/-! Smooth division recovers ineffective arrow labels on actual equal-base pairs. -/
noncomputable section
set_option autoImplicit false
namespace Examples.SmoothEtalePrincipality
open SquareKit SquareKit.ManifoldRealization SmoothEtaleBundleRealization
open scoped Manifold ContDiff
variable (G : Type) [Group G] [TopologicalSpace G] [DiscreteTopology G]

abbrev Domain := SmoothGroupoidBundleRealization.ActionDomain (objects G) (arrows G) (target G) (etale G) (target_equation G) (bundle G)
abbrev Pairs := SmoothGroupoidBundleRealization.EqualBase (objects G) (arrows G) (target G) (etale G) (target_equation G) (bundle G)
abbrev pairing := SmoothGroupoidBundleRealization.actionPairing (objects G) (arrows G) (target G) (etale G) (target_equation G) (bundle G)
abbrev act := SmoothGroupoidBundleRealization.action (objects G) (arrows G) (target G) (etale G) (target_equation G) (bundle G)
abbrev divide := SmoothGroupoidBundleRealization.division (objects G) (arrows G) (target G) (etale G) (target_equation G) (bundle G)

def labelledInput (p : Total G) (g : G) : Domain G :=
  ⟨(p, SmoothActionGroupoid.sheet g
    (SmoothGroupoidBundleRealization.anchor (objects G) (arrows G) (target G) (etale G) (target_equation G) (bundle G) p)),rfl⟩

/-- Division is smooth on the actual equality subtype, including varying points. -/
example : ContMDiff (modelWithCorners 2) (modelWithCorners 1) ∞ (divide G) :=
  SmoothGroupoidBundleRealization.division_smooth _ _ _ _ _ _

/-- The label is recovered from the geometric action pair, even for an ineffective action. -/
theorem division_label (p : Total G) (g : G) :
    (divide G (pairing G (labelledInput G p g))).1 = g :=
  congrArg (fun a : A G => a.1) (SmoothGroupoidBundleRealization.division_action _ _ _ _ _ _ (labelledInput G p g))

/-- Ineffective arrows act freely on their principal total, despite acting trivially on objects. -/
theorem action_labels_injective (p : Total G) :
    Function.Injective (fun g : G => act G (labelledInput G p g)) := by
  intro g h e
  have ep : pairing G (labelledInput G p g) = pairing G (labelledInput G p h) := by
    apply Subtype.ext
    rw [SmoothGroupoidBundleRealization.actionPairing_apply, SmoothGroupoidBundleRealization.actionPairing_apply]
    exact Prod.ext e rfl
  have eq := (pairing G).injective ep
  exact congrArg (fun q : Domain G => q.val.2.1) eq

local instance : TopologicalSpace Orbifolds.QuarterTurn.C4 := ⊥
local instance : DiscreteTopology Orbifolds.QuarterTurn.C4 := ⟨rfl⟩
example (x : Space 2) :
    act Orbifolds.QuarterTurn.C4 (labelledInput Orbifolds.QuarterTurn.C4
      (labelled Orbifolds.QuarterTurn.C4 1 x) Orbifolds.QuarterTurn.quarterTurn) ≠
    act Orbifolds.QuarterTurn.C4 (labelledInput Orbifolds.QuarterTurn.C4
      (labelled Orbifolds.QuarterTurn.C4 1 x) 1) :=
  fun e => Examples.SmoothTorsors.quarterTurn_ne_one (action_labels_injective _ _ e)

end Examples.SmoothEtalePrincipality
