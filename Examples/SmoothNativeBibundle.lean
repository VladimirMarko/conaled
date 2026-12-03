import SquareKit.SmoothNativeBibundlePrincipality
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Examples.SmoothNativeGroupoid
import Examples.SmoothTorsors

/-! Native bibundles preserve independent anchors and nonidentity smooth maps. -/
noncomputable section
set_option autoImplicit false
namespace Examples.SmoothNativeBibundle
open SquareKit SquareKit.ManifoldRealization
open scoped Manifold ContDiff

def constantAnchor := SquareKit.SmoothNativeBibundle.Unit.bibundle
  Examples.SmoothNativeGroupoid.constantAnchorBundle

theorem constantAnchor_not_leftPrincipal : ¬ constantAnchor.LeftPrincipal := by
  intro h
  exact Examples.SmoothNativeGroupoid.anchor_not_surjective h.anchor_surjective

def unshifted := SquareKit.SmoothNativeBibundle.Unit.bibundle
  Examples.SmoothNativeGroupoid.unshiftedBundle
def shifted := SquareKit.SmoothNativeBibundle.Unit.bibundle
  Examples.SmoothNativeGroupoid.shiftedBundle

def shiftMap : SquareKit.SmoothNativeBibundle.Map unshifted shifted where
  toMap := Examples.SmoothNativeGroupoid.shiftMap
  left_equivariant _ := rfl

theorem shiftMap_nonidentity : shiftMap.toFun 0 ≠ (0 : Space 1) :=
  Examples.SmoothNativeGroupoid.shiftMap_nonidentity

theorem inverse_shiftMap (x : Space 1) : shiftMap.inverse.toFun (shiftMap.toFun x) = x :=
  shiftMap.toMap.inverse_apply x
/-- The full biequivariant comparison retains the nonidentity translation. -/
theorem shiftMap_roundtrip (x : Space 1) :
    (SquareKit.SmoothNativeBibundle.Map.Realization.fromSheafMap _ _
      (SquareKit.SmoothNativeBibundle.Map.Realization.toSheafMap _ _ shiftMap)).toFun x = x - 1 :=
  congrArg (fun f : SquareKit.SmoothNativeBibundle.Map unshifted shifted => f.toFun x)
    (SquareKit.SmoothNativeBibundle.Map.Realization.fromSheafMap_toSheafMap _ _ shiftMap)

theorem shiftMap_roundtrip_nonidentity :
    (SquareKit.SmoothNativeBibundle.Map.Realization.fromSheafMap _ _
      (SquareKit.SmoothNativeBibundle.Map.Realization.toSheafMap _ _ shiftMap)).toFun 0 ≠ (0 : Space 1) := by
  rw [shiftMap_roundtrip]
  exact shiftMap_nonidentity

def identity := SquareKit.SmoothNativeBibundle.Unit.ofSmoothMap (m := 1) (n := 1) (id : Space 1 → Space 1) contMDiff_id

/-- The positive smooth-cover case exercises the native left-principality contract. -/
theorem identity_leftPrincipal : identity.LeftPrincipal := {
  anchor_etale := (Diffeomorph.refl (modelWithCorners 1) (Space 1) ∞).isLocalDiffeomorph
  anchor_surjective := Function.surjective_id
  unique_arrows x y hxy := by
    change x = y at hxy
    subst x
    refine ⟨⟨y,rfl⟩,rfl,?_⟩
    intro g _
    exact Subtype.ext g.property.symm }

example : ContMDiff (modelWithCorners 1) (modelWithCorners 1) ∞
    (identity.leftDivision identity_leftPrincipal) := identity.leftDivision_smooth identity_leftPrincipal

def recoveredConstantAnchor := SquareKit.SmoothNativeBibundle.Recovery.bibundle
  (SquareKit.SmoothNativeGroupoid.Unit.operations (Space 2))
  (SquareKit.SmoothNativeGroupoid.Unit.geometry (n := 2) (Space 2))
  (SquareKit.SmoothNativeBibundle.Realization.toBibundle _ _ constantAnchor)

/-- Recovery retains the nonsurjective anchor across the independent model dimensions. -/
theorem recoveredConstantAnchor_not_surjective : ¬ Function.Surjective recoveredConstantAnchor.right.anchor := by
  intro hs
  apply Examples.SmoothNativeGroupoid.anchor_not_surjective
  intro y
  obtain ⟨e,he⟩ := hs y
  refine ⟨(SquareKit.SmoothNativePrincipalBundle.Comparison.unitInverse constantAnchor.right).toFun e, ?_⟩
  exact ((SquareKit.SmoothNativePrincipalBundle.Comparison.unitInverse constantAnchor.right).anchor e).trans he

/-- The reconstructed unit-groupoid left action is still the identity on every input. -/
theorem recoveredConstantAnchor_action (q : recoveredConstantAnchor.LeftDomain) :
    recoveredConstantAnchor.left.act q = q.val.1 := by
  have hq : q = ⟨(q.val.1,recoveredConstantAnchor.right.projection q.val.1),rfl⟩ :=
    Subtype.ext (Prod.ext rfl q.property.symm)
  conv_lhs => rw [hq]
  exact recoveredConstantAnchor.left.unit q.val.1

/-- Structured recovery transports the nonidentity map, retaining both actions. -/
theorem recovered_shiftMap (x : Space 1) :
    (SquareKit.SmoothNativeBibundle.Comparison.unitInverse _ _ shifted).toFun
      ((SquareKit.SmoothNativeBibundle.Recovery.recoverMap _ _
        (SquareKit.SmoothNativeBibundle.Map.Realization.toSheafMap _ _ shiftMap)).toFun
          ((SquareKit.SmoothNativeBibundle.Comparison.unit _ _ unshifted).toFun x)) = x - 1 := by
  have h := congrArg (fun f : SquareKit.SmoothNativeBibundle.Map unshifted
      (SquareKit.SmoothNativeBibundle.Comparison.recovered _ _ shifted) => f.toFun x)
    (SquareKit.SmoothNativeBibundle.Comparison.unit_natural _ _ shiftMap)
  change (SquareKit.SmoothNativeBibundle.Comparison.unit _ _ shifted).toFun (shiftMap.toFun x) =
    (SquareKit.SmoothNativeBibundle.Recovery.recoverMap _ _
      (SquareKit.SmoothNativeBibundle.Map.Realization.toSheafMap _ _ shiftMap)).toFun
        ((SquareKit.SmoothNativeBibundle.Comparison.unit _ _ unshifted).toFun x) at h
  rw [← h]
  exact (SquareKit.SmoothNativeBibundle.Comparison.unitInverse _ _ shifted).toMap.apply_inverse _

theorem recovered_shiftMap_nonidentity :
    (SquareKit.SmoothNativeBibundle.Comparison.unitInverse _ _ shifted).toFun
      ((SquareKit.SmoothNativeBibundle.Recovery.recoverMap _ _
        (SquareKit.SmoothNativeBibundle.Map.Realization.toSheafMap _ _ shiftMap)).toFun
          ((SquareKit.SmoothNativeBibundle.Comparison.unit _ _ unshifted).toFun 0)) ≠ (0 : Space 1) := by
  rw [recovered_shiftMap]
  exact shiftMap_nonidentity

theorem identity_sheaf_leftPrincipal : SquareKit.SheafGroupoid.Bibundle.LeftPrincipal
    (SquareKit.SmoothNativeBibundle.Realization.toBibundle _ _ identity) :=
  (SquareKit.SmoothNativeBibundle.Principality.leftPrincipal_iff _ _ identity).mp identity_leftPrincipal

def cube (x : Space 1) : Space 1 := x ^ 3

theorem cube_smooth : ContMDiff (modelWithCorners 1) (modelWithCorners 1) ∞ cube :=
  contMDiff_iff_contDiff.mpr (contDiff_id.pow 3)

theorem real_cube_surjective : Function.Surjective (fun x : ℝ => x ^ 3) := by
  have pos (x : ℝ) (hx : 0 ≤ x) : ∃ y : ℝ, y ^ 3 = x := by
    obtain ⟨y,hy⟩ := (NNReal.powOrderIso 3 (by decide)).surjective ⟨x,hx⟩
    exact ⟨y,congrArg (fun z : NNReal => (z : ℝ)) hy⟩
  intro x
  by_cases hx : 0 ≤ x
  · exact pos x hx
  · obtain ⟨y,hy⟩ := pos (-x) (by linarith)
    refine ⟨-y,?_⟩
    calc
      (-y) ^ 3 = -(y ^ 3) := by ring
      _ = x := by rw [hy, neg_neg]

theorem cube_surjective : Function.Surjective cube := by
  intro y
  choose x hx using fun i => real_cube_surjective (y i)
  exact ⟨x,funext hx⟩

theorem cube_injective : Function.Injective cube := by
  intro x y h
  funext i
  exact (show Odd 3 from by decide).pow_injective (congrFun h i)

/-- Cubing fails the smooth-cover condition at zero despite being a smooth bijection. -/
theorem cube_not_etale : ¬ IsLocalDiffeomorph (modelWithCorners 1) (modelWithCorners 1) ∞ cube := by
  intro h
  have hd : fderiv ℝ cube (0 : Space 1) = 0 := by
    change fderiv ℝ (fun x : Space 1 => x ^ 3) 0 = 0
    simpa using (hasFDerivAt_pow (𝕜 := ℝ) (𝔸 := Space 1) (x := 0) 3).fderiv
  have hm : mfderiv (modelWithCorners 1) (modelWithCorners 1) cube (0 : Space 1) = 0 := by
    rw [mfderiv_eq_fderiv, hd]
    simp
  let e := (h 0).mfderivToContinuousLinearEquiv (by simp)
  apply (zero_ne_one : (0 : Space 1) ≠ 1)
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Space 1)).symm.injective
  apply e.injective
  change mfderiv (modelWithCorners 1) (modelWithCorners 1) cube (0 : Space 1) _ =
    mfderiv (modelWithCorners 1) (modelWithCorners 1) cube (0 : Space 1) _
  rw [hm]
  rfl

def cubeBibundle := SquareKit.SmoothNativeBibundle.Unit.ofSmoothMap cube cube_smooth

theorem cube_unique_left_arrows : SquareKit.SmoothNativePrincipalBundle.Pairing.UniqueArrows
    (p := cubeBibundle.right.anchor) cubeBibundle.right.projection_smooth
    (SquareKit.SmoothNativeGroupoid.Unit.geometry (n := 1) (Space 1)).source_etale cubeBibundle.left.act := by
  intro x y hxy
  have h : x = y := cube_injective hxy
  subst x
  refine ⟨⟨y,rfl⟩,rfl,?_⟩
  intro g _
  exact Subtype.ext g.property.symm

theorem cube_not_leftPrincipal : ¬ cubeBibundle.LeftPrincipal := fun h => cube_not_etale h.anchor_etale

theorem cube_sheaf_not_leftPrincipal : ¬ SquareKit.SheafGroupoid.Bibundle.LeftPrincipal
    (SquareKit.SmoothNativeBibundle.Realization.toBibundle _ _ cubeBibundle) :=
  fun h => cube_not_leftPrincipal ((SquareKit.SmoothNativeBibundle.Principality.leftPrincipal_iff _ _ cubeBibundle).mpr h)

/-- Equal-anchor pairs for cubing form the diagonal, parametrized smoothly without
assuming that cubing is a local diffeomorphism. -/
def cubeEqualAnchorEquiv : Space 1 ≃ {z : Space 1 × Space 1 // cube z.1 = cube z.2} where
  toFun x := ⟨(x,x),rfl⟩
  invFun z := z.val.2
  left_inv _ := rfl
  right_inv z := Subtype.ext (Prod.ext (cube_injective z.property).symm rfl)

theorem cube_diagonal_smooth : ContMDiff (modelWithCorners 1)
    ((modelWithCorners 1).prod (modelWithCorners 1)) ∞
    (fun x => (cubeEqualAnchorEquiv x).val) := contMDiff_id.prodMk contMDiff_id

/-- In this diagonal parameter, the unique left arrow is the parameter itself. -/
theorem cube_diagonal_division_smooth : ContMDiff (modelWithCorners 1) (modelWithCorners 1) ∞
    (fun x => (cubeEqualAnchorEquiv x).val.2) := contMDiff_id

section Empty
local instance : TopologicalSpace PEmpty := ⊥
local instance (n : ℕ) : ChartedSpace (Space n) PEmpty := ChartedSpace.empty _ _

def emptyBoth := SquareKit.SmoothNativeBibundle.Unit.ofSmoothMap (m := 2) (n := 1)
  (fun x : PEmpty => x) (fun x => x.elim)

theorem emptyBoth_leftPrincipal : emptyBoth.LeftPrincipal where
  anchor_etale x := x.elim
  anchor_surjective x := x.elim
  unique_arrows x := x.elim

theorem emptyBoth_sheaf_leftPrincipal : SquareKit.SheafGroupoid.Bibundle.LeftPrincipal
    (SquareKit.SmoothNativeBibundle.Realization.toBibundle _ _ emptyBoth) :=
  (SquareKit.SmoothNativeBibundle.Principality.leftPrincipal_iff _ _ emptyBoth).mp emptyBoth_leftPrincipal

abbrev RecoveredEmpty := SquareKit.SmoothNativeBibundle.Recovery.Total
  (SquareKit.SmoothNativeGroupoid.Unit.operations PEmpty)
  (SquareKit.SmoothNativeGroupoid.Unit.geometry (n := 2) PEmpty)
  (SquareKit.SmoothNativeBibundle.Realization.toBibundle _ _ emptyBoth)

theorem recoveredEmpty_isEmpty : IsEmpty RecoveredEmpty :=
  ⟨fun x => ((SquareKit.SmoothNativeBibundle.Comparison.unitInverse _ _ emptyBoth).toFun x).elim⟩
end Empty

section Noncommutative
open Examples.SmoothNativeGroupoid
local instance : TopologicalSpace S3 := ⊥
local instance : DiscreteTopology S3 := ⟨rfl⟩
local instance : MulAction S3 (Space 1) where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

def s3Identity := SquareKit.SmoothNativeBibundle.Recovery.bibundle operations geometry
  (SquareKit.SheafGroupoid.Bibundle.identity realized)

/-- Recovery provides an actual native commuting bibundle for the nonabelian groupoid. -/
example := SquareKit.SmoothNativeBibundle.Recovery.counitIso operations geometry
  (SquareKit.SheafGroupoid.Bibundle.identity realized)

/-- Its recovered left action composes in the order of the noncommuting native arrows. -/
theorem s3_recovered_left_order (e : SquareKit.SmoothNativeBibundle.Recovery.Total operations geometry
    (SquareKit.SheafGroupoid.Bibundle.identity realized)) (he : s3Identity.right.projection e = 0) :
    s3Identity.left.act ⟨(e,operations.comp gArrow hArrow rfl),he⟩ =
      s3Identity.left.act ⟨(s3Identity.left.act ⟨(e,gArrow),he⟩,hArrow),
        s3Identity.left.projection ⟨(e,gArrow),he⟩⟩ :=
  s3Identity.left.comp e gArrow hArrow rfl he

/-- The recovered right action uses the opposite order, including these S3 loops. -/
theorem s3_recovered_right_order (e : SquareKit.SmoothNativeBibundle.Recovery.Total operations geometry
    (SquareKit.SheafGroupoid.Bibundle.identity realized)) (he : s3Identity.right.anchor e = 0) :
    s3Identity.right.act ⟨(e,operations.comp gArrow hArrow rfl),he⟩ =
      s3Identity.right.act ⟨(s3Identity.right.act ⟨(e,hArrow),he⟩,gArrow),
        s3Identity.right.act_anchor ⟨(e,hArrow),he⟩⟩ :=
  s3Identity.right.act_comp e gArrow hArrow rfl he

example : operations.comp gArrow hArrow rfl ≠ operations.comp hArrow gArrow rfl :=
  composition_order
end Noncommutative

section Nonreduced
open CategoryTheory SmoothPresentationSite SmoothGeometricKL
abbrev dualParameter := representable (J := SmoothOpenSite.topology) (dual (free 0))
def kill : dualParameter ⟶ dualParameter := representableMap SmoothTorsors.killEps

theorem kill_nonidentity : SmoothTorsors.killEps ≠ 𝟙 (dual (free 0)) :=
  SmoothTorsors.killEps_nonidentity

/-- Native action realization commutes with the nonidentity dual-stage restriction. -/
example (e g : dualParameter ⟶ object 1 (Space 1))
    (he : e ≫ SquareKit.SmoothNativeBibundle.Realization.projection _ _ identity =
      g ≫ SquareKit.SmoothNativeGroupoid.Realization.source
        (SquareKit.SmoothNativeGroupoid.Unit.operations (Space 1))
        (SquareKit.SmoothNativeGroupoid.Unit.geometry (n := 1) (Space 1))) :=
  SquareKit.SmoothNativeBibundle.Realization.actionMap_natural _ _ identity e g he kill
end Nonreduced

end Examples.SmoothNativeBibundle
