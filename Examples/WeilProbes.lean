import Applications.Orbifolds.FormalTangents
import Applications.Orbifolds.WeilFifteen

/-! Test the actual represented line, product obstruction and rank-15 probe. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace Examples.WeilProbes
open CategoryTheory SquareKit FormalOpen SmoothAlgebra
open Orbifolds FormalTangents ProductTangent

def zeroPoint : point ⟶ line := (lineEquiv point).symm 0

/-- One coordinate is enough on the ordinary line at zero. -/
theorem line_lifts {V : Type} [AddCommGroup V] [Module ℝ V] [Module ℝᵐᵒᵖ V]
    [IsCentralScalar ℝ V] [Module.Finite ℝ V] (x : Fiber Unit V) :
    ∃! u, Lifts (fun _ : Unit => 𝟙 line) zeroPoint x u := by
  refine ⟨(value V).symm (x.val ()), ⟨?_, ?_⟩, ?_⟩
  · apply (lineEquiv point).injective
    have h : (x.val ()).fst = 0 := congrFun x.property ()
    rw [value_origin, Equiv.apply_symm_apply, h, map_zero, zeroPoint, Equiv.apply_symm_apply]
    rfl
  · rintro ⟨⟩
    rw [Category.comp_id, Equiv.apply_symm_apply]
  · intro u hu
    exact (value V).eq_symm_apply.mpr (by simpa using hu.2 ())

example {X : Formal} (p : ℕ → (X ⟶ line)) (o : point ⟶ X)
    (h : ∀ x : Fiber ℕ ℝ, ∃! u, Lifts p o x u) :
    ∃ x : Fiber ℕ (ℝ × ℝ), ¬ ∃ u, Lifts p o x u := by
  by_contra! he
  exact no_based_lifts p o h he

/-- A nonzero square-zero coordinate, realized by an actual chart arrow. -/
def epsilon : stage ℝ ⟶ line := (value ℝ).symm DualNumber.eps

example : value ℝ epsilon ≠ 0 ∧ value ℝ epsilon * value ℝ epsilon = 0 := by
  rw [epsilon, Equiv.apply_symm_apply]
  exact ⟨fun h => one_ne_zero (α := ℝ) (congrArg TrivSqZeroExt.snd h), DualNumber.eps_mul_eps⟩

example : leftAxis (TrivSqZeroExt.inr (1, 0)) = DualNumber.eps ∧
    rightAxis (TrivSqZeroExt.inr (1, 0)) = 0 := by
  constructor
  · exact TrivSqZeroExt.map_inr _ _
  · exact (TrivSqZeroExt.map_inr (LinearMap.snd ℝ ℝ ℝ) (1, 0)).trans rfl

open WeilFifteen

def fifteen : Nilpotent.Augmentation (WeilAlgebra ℝ) where
  residue := { WeilFifteen.augmentation ℝ with commutes' := augmentation_constant ℝ }
  order := 6
  nilpotent := WeilFifteen.nilpotent ℝ

def fifteenCoordinates : FormalOpen.Coordinates (WeilAlgebra ℝ) := by
  letI := Module.Finite.of_basis (basis ℝ)
  exact FormalOpen.Coordinates.choose fifteen

/-- The nonzero square-zero class of y⁶ survives the change to a smooth presentation. -/
example : ∃ x : fifteenCoordinates.chart fifteen ⟶ line,
    fifteenCoordinates.points fifteen x ≠ 0 ∧
      (fifteenCoordinates.points fifteen x) ^ 2 = 0 := by
  refine ⟨(fifteenCoordinates.points fifteen).symm (proj ℝ (term ℝ 0 6)), ?_⟩
  rw [Equiv.apply_symm_apply, pow_two, ← map_mul, term_mul]
  exact ⟨sixth_ne_zero ℝ, high_zero ℝ (by decide)⟩

/-- Scalar extension preserves the two-direction square at the algebra level. -/
example (S : Type) [CommRing S] [Algebra ℝ S] :
    Function.Bijective (TensorPullback.tensorComparison S axes_commute) :=
  TensorPullback.bijective_of_flat S axes_commute axes_pullback

/-- Distinct dual points can glue over the same scalar. -/
example : ∃! z : Unit → (stage (ℝ × ℝ) ⟶ line),
    (∀ i, change (LinearMap.fst ℝ ℝ ℝ) ≫ z i = epsilon) ∧
    (∀ i, change (LinearMap.snd ℝ ℝ ℝ) ≫ z i = (value ℝ).symm 0) := by
  apply glue_axes (fun _ => epsilon) (fun _ => (value ℝ).symm 0)
  intro _
  apply (lineEquiv point).injective
  rw [value_origin, value_origin, epsilon, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

end Examples.WeilProbes
