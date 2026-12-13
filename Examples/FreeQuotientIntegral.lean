import SquareKit.FreeQuotientIntegral
import Examples.QuotientArea
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.Dynamics.Ergodic.AddCircle
import Mathlib.Topology.Covering.Quotient

/-! A connected angle-doubling cover, product sheets and the stabilizer obstruction. -/
open MeasureTheory Set SquareKit.FiniteQuotient MulAction
open scoped ENNReal Pointwise
noncomputable section
namespace Examples.Antipodal
variable (T : ℝ) [Fact (0 < T)]
def half : AddCircle T := ↑(T / 2)
abbrev H := AddSubgroup.zmultiples (half T)
abbrev G := Multiplicative (H T)

theorem order : addOrderOf (half T) = 2 := by
  simpa [half] using AddCircle.addOrderOf_period_div (p := T) (by decide : 0 < 2)

theorem card : Nat.card (G T) = 2 := (Nat.card_zmultiples (half T)).trans (order T)

local instance : Finite (G T) := Nat.finite_of_card_ne_zero (by rw [card]; decide)

local instance : MeasurableConstSMul (G T) (AddCircle T) :=
  ⟨fun _ => measurable_const.add measurable_id⟩

local instance : SMulInvariantMeasure (G T) (AddCircle T) volume :=
  ⟨fun g _ hs => (measurePreserving_add_left volume (g.toAdd.val)).measure_preimage hs.nullMeasurableSet⟩

omit [Fact (0 < T)] in
theorem free (g : G T) (x : AddCircle T) (h : g • x = x) : g = 1 := by
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  exact add_right_cancel (h.trans (zero_add x).symm)

/-- An open semicircle misses its endpoints. The partition is only a.e. -/
def arc := Metric.ball (0 : AddCircle T) (T / 4)

theorem domain : IsFundamentalDomain (G T) (arc T) volume := by
  have h := AddCircle.isAddFundamentalDomain_of_ae_ball (arc T) (half T) 0
    (addOrderOf_pos_iff.mp (by rw [order]; decide)) (by rw [order]; norm_num [arc])
  exact ⟨h.nullMeasurableSet,h.ae_covers,h.aedisjoint⟩

def double (x : AddCircle T) := (2 : ℕ) • x

theorem double_invariant (g : G T) (x : AddCircle T) : double T (g • x) = double T x := by
  change (2 : ℕ) • (g.toAdd.val + x) = _
  obtain ⟨k,hk⟩ := g.toAdd.property
  rw [smul_add, ← hk, smul_comm, ← order T, addOrderOf_nsmul_eq_zero, smul_zero, zero_add]
  rw [order]
  rfl

abbrev Q := orbitRel.Quotient (G T) (AddCircle T)

def projection : Q T → AddCircle T := Quotient.lift (double T) (by
  intro x y h
  obtain ⟨g,rfl⟩ := orbitRel_apply.mp h
  exact double_invariant T g y)

theorem double_map : MeasurePreserving (double T) volume volume := by
  unfold double
  simpa [double, two_smul] using
    Measure.measurePreserving_zsmul (volume : Measure (AddCircle T)) (by decide : (2 : ℤ) ≠ 0)

theorem projection_map : MeasurePreserving (projection T) (measure (G T) volume)
    ((2 : ℝ≥0∞)⁻¹ • volume) := by
  have hm : Measurable (projection T) := measurable_from_quotient.mpr (double_map T).measurable
  refine ⟨hm, ?_⟩
  rw [SquareKit.FiniteQuotient.measure, card, Measure.map_smul _ hm.aemeasurable, Measure.map_map hm measurable_quotient_mk'']
  change (↑(2 : ℕ) : ℝ≥0∞)⁻¹ • Measure.map (double T) volume = _
  rw [(double_map T).map_eq, Nat.cast_ofNat]

theorem injective : Function.Injective (projection T) := by
  intro u v
  induction u using Quotient.inductionOn with
  | _ x =>
    induction v using Quotient.inductionOn with
    | _ y =>
      intro h
      change (2 : ℕ) • x = (2 : ℕ) • y at h
      have hz : (2 : ℕ) • (x-y) = 0 := by rw [smul_sub,h,sub_self]
      obtain ⟨m,hm,he⟩ := (AddCircle.nsmul_eq_zero_iff (by decide : 0 < 2)).mp hz
      have hs : x-y ∈ H T := by
        rw [← he]
        interval_cases m
        · simp
        · norm_num
          rw [one_div, ← div_eq_inv_mul]
          exact AddSubgroup.mem_zmultiples (half T)
      exact Quotient.sound (orbitRel_apply.mpr
        ⟨Multiplicative.ofAdd ⟨x-y,hs⟩, sub_add_cancel x y⟩)

theorem surjective : Function.Surjective (projection T) := by
  intro y
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective y
  refine ⟨⟦((x / 2 : ℝ) : AddCircle T)⟧, ?_⟩
  change (2 : ℕ) • ((x / 2 : ℝ) : AddCircle T) = ↑x
  rw [← AddCircle.coe_nsmul, two_smul, add_halves]

theorem connected_cover : ConnectedSpace (AddCircle T) ∧ IsCoveringMap (double T) := by
  refine ⟨inferInstance, ?_⟩
  let f : AddCircle T →+ AddCircle T := AddMonoidHom.mk' (double T) (fun x y => smul_add _ x y)
  have hc : Continuous f := continuous_id.nsmul 2
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨q,rfl⟩ := surjective T y
    induction q using Quotient.inductionOn with
    | _ z => exact ⟨z,rfl⟩
  have hq := hc.isClosedMap.isQuotientMap hc hs
  have hf : (f.ker : Set (AddCircle T)).Finite := by
    apply (Set.finite_range (fun m : Fin 2 => (((m.val : ℝ) / 2 * T) : AddCircle T))).subset
    intro x hx
    obtain ⟨m,hm,e⟩ := (AddCircle.nsmul_eq_zero_iff (by decide : 0 < 2)).mp
      (show (2 : ℕ) • x = 0 from hx)
    exact ⟨⟨m,hm⟩, by simpa using e⟩
  exact (hq.isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom hf.isDiscrete).isCoveringMap

theorem seam : double T (half T) = double T 0 := by
  unfold double
  rw [smul_zero, ← order T, addOrderOf_nsmul_eq_zero]

theorem angular_length :
    (∫ _ : Q T, (1 : ℝ) ∂measure (G T) volume) = T / 2 ∧
    0 < T / 2 ∧ T / 2 < ∫ _ : Q T, (1 : ℝ) ∂(volume.map Quotient.mk'') := by
  have ht : 0 < T := Fact.out
  simp [integral_const, Measure.real, SquareKit.FiniteQuotient.measure, card,
    Measure.map_apply measurable_quotient_mk'' MeasurableSet.univ, AddCircle.measure_univ,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.le]
  constructor <;> linarith

theorem arc_measure : Measure.map (double T) (volume.restrict (arc T)) =
    (2 : ℝ≥0∞)⁻¹ • volume := by
  have h := (projection_map T).map_eq
  rw [fundamental_measure (G T) (domain T),
    Measure.map_map (projection_map T).measurable measurable_quotient_mk''] at h
  exact h

/-- The angle coordinate doubles. Using a half-open interval assigns the
seam to the right endpoint. The pushforward of length on one such sheet
is half of angular length on the circle of period T. -/
theorem angle_chart :
    Measure.map (fun x : ℝ => double T x) (volume.restrict (Ioc 0 (T / 2))) =
      (2 : ℝ≥0∞)⁻¹ • (volume : Measure (AddCircle T)) := by
  let p : ℝ → AddCircle T := fun x => ↑x
  have hm := AddCircle.measurePreserving_mk T 0
  have he : (fun x : ℝ => double T x) = p ∘ (fun x => 2 * x) := by
    ext x
    change (2 : ℕ) • (x : AddCircle T) = ↑(2 * x)
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
  have hs : Ioc 0 (T / 2) = (fun x => 2 * x) ⁻¹' Ioc 0 (0 + T) := by
    ext x
    simp only [mem_preimage, mem_Ioc]
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  have hd : Measurable (fun x : ℝ => 2 * x) := by fun_prop
  rw [he, hs, ← Measure.map_map hm.measurable hd, ← Measure.restrict_map hd measurableSet_Ioc,
    Real.map_volume_mul_left (by norm_num : (2 : ℝ) ≠ 0), Measure.restrict_smul,
    Measure.map_smul _ hm.measurable.aemeasurable, hm.map_eq,
    abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

end Examples.Antipodal
end

noncomputable section
namespace Examples.FreeQuotient
open MeasureTheory SquareKit.FiniteQuotient MulAction Set
attribute [local instance] sheetAction
variable {H X : Type*} [Group H] [MeasurableSpace H] [Fintype H] [MeasurableSingletonClass H]
  [MeasurableSpace X]

def first (H X : Type*) [One H] : Set (H × X) := {p | p.1 = 1}

omit [Fintype H] in
theorem first_domain (μ : Measure X) : IsFundamentalDomain (H × Unit) (first H X) (copies H μ) := by
  apply IsFundamentalDomain.mk' (measurable_fst (measurableSet_singleton 1)).nullMeasurableSet
  intro p
  refine ⟨(p.1⁻¹,()), inv_mul_cancel _, ?_⟩
  intro a ha
  exact Prod.ext (eq_inv_of_mul_eq_one_left ha) (Subsingleton.elim _ _)

omit [Fintype H] in
/-- The base measure is given independently. On any measurable chart U
only the summand with label one contributes to its selected lift. -/
theorem chart (μ : Measure X) {U : Set X} (hu : MeasurableSet U) :
    ((copies H μ).restrict (first H X ∩ Prod.snd ⁻¹' U)).map Prod.snd = μ.restrict U := by
  ext s hs
  rw [Measure.map_apply measurable_snd hs, Measure.restrict_apply (measurable_snd hs),
    Measure.restrict_apply hs, copies]
  have hm : MeasurableSet (Prod.snd ⁻¹' s ∩ (first H X ∩ Prod.snd ⁻¹' U)) :=
    (measurable_snd hs).inter ((measurable_fst (measurableSet_singleton 1)).inter (measurable_snd hu))
  rw [Measure.sum_apply _ hm, tsum_eq_single (1 : H)]
  · erw [Measure.map_apply (measurable_const.prodMk measurable_id) hm]
    congr 1
    ext x
    simp [first]
  · intro h hn
    erw [Measure.map_apply (measurable_const.prodMk measurable_id) hm]
    simp [first, preimage_inter, hn]

def basePoint : orbitRel.Quotient (H × Unit) (H × X) → X :=
  Quotient.lift Prod.snd (by
    intro x y h
    obtain ⟨g,rfl⟩ := orbitRel_apply.mp h
    exact one_smul Unit y.2)

theorem base_measure (μ : Measure X) {ι : Type*} [Countable ι] (U : ι → Set X)
    (hm : ∀ i, MeasurableSet (U i)) (hd : Pairwise (Function.onFun Disjoint U))
    (hu : ⋃ i, U i = univ) :
    MeasurePreserving basePoint (SquareKit.FiniteQuotient.measure (H × Unit) (copies H μ)) μ := by
  have hp := copies_preserving Unit H μ (fun g => by cases g; exact MeasurePreserving.id μ)
  let _ : MeasurableConstSMul (H × Unit) (H × X) := ⟨fun g => (hp g).measurable⟩
  let _ : SMulInvariantMeasure (H × Unit) (H × X) (copies H μ) :=
    ⟨fun g _ hs => (hp g).measure_preimage hs.nullMeasurableSet⟩
  exact covering_measure _ (first_domain μ) basePoint (measurable_from_quotient.mpr measurable_snd)
    μ U hm hd hu (fun i => chart μ (hm i))

/-- Recover the product-sheet formula from local compatibility, without
using the global sheet comparison. -/
theorem first_integral (μ : Measure X) (f : X → ℝ) (hf : Measurable f) :
    (∫ y, descend Unit f (fun g x => by cases g; rfl) (sheetOrbits Unit H y)
      ∂SquareKit.FiniteQuotient.measure (H × Unit) (copies H μ)) = ∫ x, f x ∂μ := by
  have hp := base_measure (H := H) μ (fun _ : Unit => univ) (fun _ => MeasurableSet.univ)
    (fun i j h => (h (Subsingleton.elim i j)).elim) (by ext x; simp)
  have he : (fun y => descend Unit f (fun g x => by cases g; rfl) (sheetOrbits Unit H y)) =
      f ∘ basePoint := by
    funext y
    induction y using Quotient.inductionOn with
    | _ x => rfl
  rw [he]
  exact (integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable).symm.trans
    (by rw [hp.map_eq])

open Orbifolds.QuarterTurn Orbifold.QuotientArea

/-- On the trivial action the entire disk is a transversal, yet the
positive integral over it is too large. On the rotation action all
nonzero stabilizers are trivial and the exceptional orbit is null. -/
theorem stabilizers :
    (∀ x : Disk, (x : ℂ) ≠ 0 → stabilizer C4 x = ⊥) ∧ quotient {⟦origin⟧} = 0 ∧
    (let _action : MulAction C4 Disk :=
      { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
     let w := descend C4 (fun x : Disk => QuotientArea.radial x) (fun _ _ => rfl)
     (∀ x y : Disk, (⟦x⟧ : orbitRel.Quotient C4 Disk) = ⟦y⟧ ↔ x = y) ∧
       (∫ y, w y ∂SquareKit.FiniteQuotient.measure C4 area) <
       ∫ x : Disk, QuotientArea.radial x ∂area) :=
  ⟨nonzero_stabilizer, origin_null, QuotientArea.ineffective.1, QuotientArea.ineffective.2.2⟩

end Examples.FreeQuotient
