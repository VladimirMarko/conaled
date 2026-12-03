import SquareKit.SmoothNativePrincipalComparison
import Mathlib.Data.Fintype.Perm

/-! Native unit and action groupoids retain their carriers and noncommutative conventions. -/
noncomputable section
set_option autoImplicit false
namespace Examples.SmoothNativeGroupoid
open SquareKit SquareKit.ManifoldRealization
open scoped Manifold ContDiff

example : (SquareKit.SmoothNativeGroupoid.Unit.operations (Space 1)).Geometry (n := 1) :=
  SquareKit.SmoothNativeGroupoid.Unit.geometry (Space 1)

abbrev S3 := Equiv.Perm (Fin 3)
local instance : TopologicalSpace S3 := ⊥
local instance : DiscreteTopology S3 := ⟨rfl⟩
local instance : MulAction S3 (Space 1) where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

abbrev operations := SquareKit.SmoothNativeGroupoid.Action.operations (n := 1) (G := S3) (M := Space 1)
example : operations.Geometry (n := 1) :=
  SquareKit.SmoothNativeGroupoid.Action.geometry (fun _ => contMDiff_id)

def g : S3 := Equiv.swap 0 1
def h : S3 := Equiv.swap 1 2
abbrev Arrow := SmoothActionGroupoid.ArrowModel (d := 1) (G := S3) (M := Space 1)
def gArrow : Arrow := (g,0)
def hArrow : Arrow := (h,0)

theorem composition_label : (operations.comp gArrow hArrow rfl).1 = h * g := rfl

theorem composition_order : operations.comp gArrow hArrow rfl ≠ operations.comp hArrow gArrow rfl := by
  intro e
  have he := congrArg (fun a : Arrow => a.1 (0 : Fin 3)) e
  change (h * g) (0 : Fin 3) = (g * h) (0 : Fin 3) at he
  exact (by decide : (h * g) (0 : Fin 3) ≠ (g * h) (0 : Fin 3)) he

/-- A left MulAction becomes the native right action by inverting its arrow label. -/
def rightAction (p : S3) (a : Arrow) : S3 := a.1⁻¹ * p

theorem inverse_action_convention (p : S3) :
    rightAction p (operations.comp gArrow hArrow rfl) = rightAction (rightAction p hArrow) gArrow := by
  change (h * g)⁻¹ * p = g⁻¹ * (h⁻¹ * p)
  rw [mul_inv_rev, mul_assoc]

/-- The uninverted left action fails the right-action equation for these same native arrows. -/
theorem uninverted_action_fails :
    (operations.comp gArrow hArrow rfl).1 * (1 : S3) ≠ g * (h * 1) := by
  intro e
  have he := congrArg (fun a : S3 => a (0 : Fin 3)) e
  change (h * g) (0 : Fin 3) = (g * h) (0 : Fin 3) at he
  exact (by decide : (h * g) (0 : Fin 3) ≠ (g * h) (0 : Fin 3)) he

abbrev geometry := SquareKit.SmoothNativeGroupoid.Action.geometry (n := 1) (fun _ : S3 => contMDiff_id (M := Space 1))
abbrev realized := SquareKit.SmoothNativeGroupoid.Realization.operations operations geometry

/-- The same noncommutative native operations act coherently over arbitrary sheaves. -/
theorem allStage_associativity {X : CategoryTheory.Sheaf SmoothOpenSite.topology Type}
    {a b c d : realized.Object X} (f : realized.Arrow a b) (g : realized.Arrow b c)
    (h : realized.Arrow c d) :
    (f.comp realized g).comp realized h = f.comp realized (g.comp realized h) :=
  SquareKit.SmoothNativeGroupoid.Realization.assoc operations geometry f g h

/-- Right principality allows an arbitrary anchor, including a constant anchor
between manifolds of different dimensions. -/
def constantAnchorBundle := SquareKit.SmoothNativePrincipalBundle.Unit.bundle (m := 2) (n := 1)
  (fun _ : Space 2 => (0 : Space 1)) contMDiff_const

example : Function.Surjective constantAnchorBundle.projection :=
  constantAnchorBundle.projection_surjective

example : ContMDiff (modelWithCorners 2) (modelWithCorners 1) ∞ constantAnchorBundle.division :=
  constantAnchorBundle.division_smooth

theorem anchor_not_surjective : ¬ Function.Surjective constantAnchorBundle.anchor := by
  intro hs
  obtain ⟨x,hx⟩ := hs (1 : Space 1)
  have h01 := congrFun hx (0 : Fin 1)
  exact zero_ne_one (show (0 : ℝ) = 1 from h01)

/-- The nonsurjective cross-dimension anchor still gives a principal sheaf bundle. -/
def constantAnchorSheafBundle :=
  SquareKit.SmoothNativePrincipalBundle.Principal.Realization.toPrincipal constantAnchorBundle

example : CategoryTheory.Presheaf.IsLocallySurjective SmoothOpenSite.topology
    constantAnchorSheafBundle.toAction.projection.hom :=
  constantAnchorSheafBundle.isLocallySurjective

def shift : Diffeomorph (modelWithCorners 1) (modelWithCorners 1) (Space 1) (Space 1) ∞ where
  toFun x := x + 1
  invFun x := x - 1
  left_inv := fun x => add_sub_cancel_right x 1
  right_inv := fun x => sub_add_cancel x 1
  contMDiff_toFun := contMDiff_id.add contMDiff_const
  contMDiff_invFun := contMDiff_id.sub contMDiff_const

def unshiftedBundle := SquareKit.SmoothNativePrincipalBundle.Unit.bundle (m := 1) (n := 1)
  (fun _ : Space 1 => (0 : Space 1)) contMDiff_const
def shiftedBundle := SquareKit.SmoothNativePrincipalBundle.Unit.bundleOfDiffeomorph (n := 1)
  shift (fun _ : Space 1 => (0 : Space 1)) contMDiff_const

def shiftMap : SquareKit.SmoothNativePrincipalBundle.Map unshiftedBundle shiftedBundle where
  toFun x := x - 1
  smooth := contMDiff_id.sub contMDiff_const
  projection := fun x => sub_add_cancel x 1
  anchor _ := rfl
  equivariant _ := rfl

theorem shiftMap_nonidentity : shiftMap.toFun 0 ≠ (0 : Space 1) := by
  intro h
  have he := congrFun h (0 : Fin 1)
  norm_num [shiftMap] at he

/-- The full Hom comparison retains a nonidentity map between different projections. -/
theorem shiftMap_roundtrip (x : Space 1) :
    (SquareKit.SmoothNativePrincipalBundle.Map.Realization.fromSheafMap
      (SquareKit.SmoothNativePrincipalBundle.Map.Realization.toSheafMap shiftMap)).toFun x = x - 1 :=
  congrArg (fun f => f.toFun x)
    (SquareKit.SmoothNativePrincipalBundle.Map.Realization.fromSheafMap_toSheafMap shiftMap)

/-- Native recovery retains the nonidentity map through both global comparison maps. -/
theorem recovered_shiftMap (x : Space 1) :
    (SquareKit.SmoothNativePrincipalBundle.Comparison.unitInverse shiftedBundle).toFun
      ((SquareKit.SmoothNativePrincipalBundle.Recovery.recoverMap _ _
        (SquareKit.SmoothNativePrincipalBundle.Map.Realization.toSheafMap shiftMap)).toFun
          ((SquareKit.SmoothNativePrincipalBundle.Comparison.unit unshiftedBundle).toFun x)) = x - 1 := by
  have h := congrArg (fun f => f.toFun x)
    (SquareKit.SmoothNativePrincipalBundle.Comparison.unit_natural shiftMap)
  change (SquareKit.SmoothNativePrincipalBundle.Comparison.unit shiftedBundle).toFun (shiftMap.toFun x) =
    (SquareKit.SmoothNativePrincipalBundle.Recovery.recoverMap _ _
      (SquareKit.SmoothNativePrincipalBundle.Map.Realization.toSheafMap shiftMap)).toFun
        ((SquareKit.SmoothNativePrincipalBundle.Comparison.unit unshiftedBundle).toFun x) at h
  rw [← h]
  exact (SquareKit.SmoothNativePrincipalBundle.Comparison.unitInverse shiftedBundle).apply_inverse _

/-- The recovery comparison has not collapsed the shift to the identity at zero. -/
theorem recovered_shiftMap_nonidentity :
    (SquareKit.SmoothNativePrincipalBundle.Comparison.unitInverse shiftedBundle).toFun
      ((SquareKit.SmoothNativePrincipalBundle.Recovery.recoverMap _ _
        (SquareKit.SmoothNativePrincipalBundle.Map.Realization.toSheafMap shiftMap)).toFun
          ((SquareKit.SmoothNativePrincipalBundle.Comparison.unit unshiftedBundle).toFun 0)) ≠ (0 : Space 1) := by
  rw [recovered_shiftMap]
  exact shiftMap_nonidentity

section Empty
local instance : TopologicalSpace PEmpty := ⊥
local instance (n : ℕ) : ChartedSpace (Space n) PEmpty := ChartedSpace.empty _ _

/-- An empty base is allowed with a nonempty object manifold and independent dimensions. -/
def emptyBundle := SquareKit.SmoothNativePrincipalBundle.Unit.bundle (m := 2) (n := 1)
  (fun x : PEmpty => (PEmpty.elim x : Space 1)) (fun x => PEmpty.elim x)

abbrev RecoveredEmpty := SquareKit.SmoothNativePrincipalBundle.Recovery.Total
  (SquareKit.SmoothNativeGroupoid.Unit.operations (Space 1))
  (SquareKit.SmoothNativeGroupoid.Unit.geometry (Space 1))
  (SquareKit.SmoothNativePrincipalBundle.Principal.Realization.toPrincipal emptyBundle)

/-- The global recovery creates no points when the original native total is empty. -/
theorem recoveredEmpty_isEmpty : IsEmpty RecoveredEmpty :=
  ⟨fun x => PEmpty.elim ((SquareKit.SmoothNativePrincipalBundle.Comparison.unitInverse emptyBundle).toFun x)⟩
end Empty

end Examples.SmoothNativeGroupoid
