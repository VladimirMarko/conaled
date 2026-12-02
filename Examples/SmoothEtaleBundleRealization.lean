import SquareKit.SmoothGroupoidBundleActionLaws
import SquareKit.SmoothActionGroupoid
import Examples.SmoothTorsors

/-! Global gluing recovers regular bundles over a different-dimensional base,
including distinct ineffective isotropy labels. -/
noncomputable section
set_option autoImplicit false
namespace Examples.SmoothEtaleBundleRealization
open CategoryTheory SquareKit SquareKit.ManifoldRealization SquareKit.SheafGroupoid
open scoped Manifold ContDiff

variable (G : Type) [Group G] [TopologicalSpace G] [DiscreteTopology G]
local instance : MulAction G (Space 1) where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

omit [TopologicalSpace G] [DiscreteTopology G] in
theorem smoothAction (g : G) : ContMDiff (modelWithCorners 1) (modelWithCorners 1) ∞
    (fun x : Space 1 => g • x) := contMDiff_id
abbrev H := (SmoothActionGroupoid.groupoid (smoothAction G)).toOperations
abbrev A := SmoothActionGroupoid.ArrowModel (d := 1) (G := G) (M := Space 1)
abbrev target : A G → Space 1 := SmoothActionGroupoid.target
abbrev etale := SmoothActionGroupoid.target_etale' (smoothAction G)
abbrev objects : object 1 (Space 1) ≅ (H G).objects := Iso.refl _
abbrev arrows : object 1 (A G) ≅ (H G).arrows := Iso.refl _
theorem target_equation : map (target G) (etale G).contMDiff ≫ (objects G).hom =
    (arrows G).hom ≫ (H G).target := by
  simp only [objects, arrows, Iso.refl_hom]
  exact (SmoothActionGroupoid.groupoid_target (smoothAction G)).symm

def constantAnchor : Space 2 → Space 1 := fun _ => 0
theorem anchorSmooth : ContMDiff (modelWithCorners 2) (modelWithCorners 1) ∞
    constantAnchor := contMDiff_const
abbrev localObject : (H G).Object (object 2 (Space 2)) := ⟨map constantAnchor anchorSmooth⟩
abbrev bundle := Bundle.regular (H G) (localObject G)
abbrev Total := SmoothGroupoidBundleRealization.Total (objects G) (arrows G)
  (target G) (etale G) (target_equation G) (bundle G)
abbrev realization := SmoothGroupoidBundleRealization.realizationIso (objects G) (arrows G)
  (target G) (etale G) (target_equation G) (bundle G)

/-- The recovered total has the base dimension, although the groupoid has dimension one. -/
example : IsManifold (modelWithCorners 2) ∞ (Total G) := inferInstance
example : Function.Surjective (SmoothGroupoidBundleRealization.projection (objects G) (arrows G)
    (target G) (etale G) (target_equation G) (bundle G)) :=
  SmoothGroupoidBundleRealization.projection_surjective _ _ _ _ _ _

abbrev Direct := SmoothEtalePullback.Model anchorSmooth (etale G)
def directIso : object 2 (Direct G) ≅ Bundle.total (bundle G) :=
  SmoothEtalePullback.regularModelIso (objects G) (arrows G) (Iso.refl _) (localObject G)
    constantAnchor anchorSmooth (target G) (etale G) (by simp only [objects, Iso.refl_hom]; rfl) (target_equation G)

/-- Independent regular-pullback and global-gluing constructions agree smoothly. -/
def comparison : Diffeomorph (modelWithCorners 2) (modelWithCorners 2) (Total G) (Direct G) ∞ :=
  reconstructIso (realization G ≪≫ (directIso G).symm)

def labelled (g : G) (x : Space 2) : Total G :=
  (comparison G).symm ⟨(x, SmoothActionGroupoid.sheet g 0),rfl⟩

/-- Ineffective arrows are retained as distinct points of the regular torsor. -/
theorem labelled_injective (x : Space 2) : Function.Injective (fun g : G => labelled G g x) := by
  intro g h e
  have k := (comparison G).symm.injective e
  exact congrArg (fun z : Direct G => z.val.2.1) k

local instance : TopologicalSpace Orbifolds.QuarterTurn.C4 := ⊥
local instance : DiscreteTopology Orbifolds.QuarterTurn.C4 := ⟨rfl⟩
example (x : Space 2) : labelled Orbifolds.QuarterTurn.C4 Orbifolds.QuarterTurn.quarterTurn x ≠
    labelled Orbifolds.QuarterTurn.C4 1 x :=
  fun h => Examples.SmoothTorsors.quarterTurn_ne_one (labelled_injective _ x h)

end Examples.SmoothEtaleBundleRealization
