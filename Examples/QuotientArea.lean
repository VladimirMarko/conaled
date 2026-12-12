import Applications.Orbifold.QuotientArea
import Examples.DiskIntegral
import SquareKit.FiniteGroupoidPushforward

/-! Checks separating smooth quotient area, fixed-point counting and
a completely ineffective action. -/
noncomputable section
namespace Examples.QuotientArea
open MeasureTheory Orbifold.QuotientArea Orbifold.DiskAtlas Orbifolds.QuarterTurn
open SquareKit DiskIntegral
open scoped ContDiff

/-- Composing with squared radius makes the test invariant independently
of which smooth bump was chosen. -/
def radial (z : ℂ) : ℝ := test ((‖z‖^2 : ℝ) : ℂ)

theorem radial_smooth : ContDiff ℝ ∞ radial :=
  test_smooth.comp (Complex.ofRealCLM.contDiff.comp (contDiff_id.norm_sq ℝ))

theorem radial_support : tsupport radial ⊆ Metric.closedBall 0 (3/4) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro z hz
  have h : ((‖z‖^2 : ℝ) : ℂ) ∈ Function.support (test : ℂ → ℝ) := hz
  rw [test.support_eq, Metric.mem_ball, dist_zero_right, Complex.norm_of_nonneg (sq_nonneg _)] at h
  change ‖z‖^2 < 1/2 at h
  rw [Metric.mem_closedBall, dist_zero_right]
  nlinarith

theorem radial_invariant (g : C4) (x : Disk) : radial (g • x : Disk) = radial x := by
  simp [radial, disk_smul_coe, Complex.norm_eq_one_of_mem_rootsOfUnity g.property]

theorem radial_ordinary : 0 < ∫ x : Disk, radial x ∂area := by
  have hs : tsupport radial ⊆ Metric.ball 0 1 :=
    radial_support.trans (Metric.closedBall_subset_ball (by norm_num))
  have hc : HasCompactSupport radial :=
    (isCompact_closedBall (0 : ℂ) _).of_isClosed_subset (isClosed_tsupport _) radial_support
  rw [area_integral, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · apply (continuous_weighted radial_smooth.continuous hs).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (compact_weighted hc) _ (x := 0)
    · rw [weighted_unit, radial]
      simp [test.one_of_mem_closedBall (Metric.mem_closedBall_self test.rIn_pos.le)]
    · intro z
      rw [weighted_unit]
      exact mul_nonneg test.nonneg (div_nonneg (by norm_num) (sq_nonneg _))
  · intro z hz
    have h : z ∉ tsupport radial := fun h => hz (hs h)
    rw [weighted_unit, (notMem_tsupport_iff_eventuallyEq.mp h).eq_of_nhds, Pi.zero_apply, zero_mul]

theorem radial_quotient :
    let w := FiniteQuotient.descend C4 (fun x : Disk => radial x) radial_invariant
    Integrable w quotient ∧ 0 < ∫ y, w y ∂quotient := by
  have hc : HasCompactSupport radial :=
    (isCompact_closedBall (0 : ℂ) _).of_isClosed_subset (isClosed_tsupport _) radial_support
  obtain ⟨h,eq,_⟩ := disk_integral radial_smooth hc
    (radial_support.trans (Metric.closedBall_subset_ball (by norm_num))) radial_invariant
  refine ⟨h, ?_⟩
  rw [eq, ← area_integral]
  exact mul_pos (by norm_num) radial_ordinary

open CategoryTheory GroupoidIntegral in
theorem fixed_point :
    Nat.card (MulAction.stabilizer C4 origin) = 4 ∧
    integral (fun _ : Classes (SingleObj (MulAction.stabilizer C4 origin)) => 1) = 1/4 ∧
    quotient {⟦origin⟧} = 0 := by
  have h := (Nat.card_congr originStabilizer.toEquiv).trans card_C4
  exact ⟨h, by rw [single_integral, h]; norm_num, origin_null⟩

/-- On the same disk with the trivial action every orbit is a singleton.
The original area measure still differs from the normalized one. -/
theorem ineffective :
    let _action : MulAction C4 Disk :=
      { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
    let w := FiniteQuotient.descend C4 (fun x : Disk => radial x) (fun _ _ => rfl)
    (∀ (x y : Disk), (⟦x⟧ : MulAction.orbitRel.Quotient C4 Disk) = ⟦y⟧ ↔ x = y) ∧
    (∫ y, w y ∂FiniteQuotient.measure C4 area) = (1/4) * ∫ x : Disk, radial x ∂area ∧
    (∫ y, w y ∂FiniteQuotient.measure C4 area) < ∫ x : Disk, radial x ∂area := by
  intro _action w
  constructor
  · intro x y
    rw [Quotient.eq, MulAction.orbitRel_apply]
    exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨1, h.symm⟩⟩
  · have hm : Measurable w := FiniteQuotient.measurable_descend C4
      (radial_smooth.continuous.measurable.comp measurable_subtype_coe) _
    rw [FiniteQuotient.integral C4 area w hm, card_C4]
    change (↑(4 : ℕ) : ℝ)⁻¹ * (∫ x : Disk, radial x ∂area) = _ ∧
      (↑(4 : ℕ) : ℝ)⁻¹ * (∫ x : Disk, radial x ∂area) < _
    norm_num
    linarith [radial_ordinary]

section Copies
local instance : MeasurableSpace C4 := ⊤
local instance : MeasurableSingletonClass C4 := ⟨fun _ => trivial⟩
local instance : Fintype C4 := Fintype.ofFinite _
attribute [local instance] FiniteQuotient.sheetAction

/-- Four copies of the disk with sixteen acting labels give the same
integral for every quotient observable. -/
example (w : MulAction.orbitRel.Quotient C4 Disk → ℝ) :
    (∫ y, w (FiniteQuotient.sheetOrbits C4 C4 y)
      ∂FiniteQuotient.measure (C4 × C4) (FiniteQuotient.copies C4 area)) =
      ∫ y, w y ∂quotient :=
  FiniteQuotient.sheet_integral C4 C4 area w

example (a : C4 × C4) :
    MeasurePreserving (fun p : C4 × Disk => a • p)
      (FiniteQuotient.copies C4 area) (FiniteQuotient.copies C4 area) :=
  FiniteQuotient.copies_preserving C4 C4 area area_preserving a

end Copies

end Examples.QuotientArea
