import SquareKit.FiniteGroupoidIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.GroupTheory.GroupAction.Basic

/-! Integration on a finite global quotient. The measurable space is the
orbit space. Its measure remembers the order of the presenting group,
including any ineffective kernel. For a density on a manifold one uses
its invariant measure, or descends the density relative to an invariant
reference measure. The pushforward calculation itself needs no invariance
of the reference measure. -/
noncomputable section
namespace SquareKit.FiniteQuotient
open MeasureTheory MulAction
open scoped ENNReal
variable (G : Type*) [Group G] {X : Type*} [MulAction G X]

def descend (f : X → ℝ) (h : ∀ g : G, ∀ x, f (g • x) = f x) :
    orbitRel.Quotient G X → ℝ :=
  Quotient.lift f (by
    intro x y hxy
    obtain ⟨g,rfl⟩ := orbitRel_apply.mp hxy
    exact h g y)

variable [MeasurableSpace X]

theorem measurable_descend {f : X → ℝ} (hf : Measurable f)
    (h : ∀ g : G, ∀ x, f (g • x) = f x) :
    Measurable (descend G f h) := measurable_from_quotient.mpr hf

/-- Push Lebesgue or counting mass to orbits, divided by the full group order. -/
def measure [Finite G] (μ : Measure X) : Measure (orbitRel.Quotient G X) :=
  (Nat.card G : ℝ≥0∞)⁻¹ • μ.map Quotient.mk''

variable [Finite G]

theorem integral (μ : Measure X) (w : orbitRel.Quotient G X → ℝ) (hw : Measurable w) :
    (∫ y, w y ∂measure G μ) = (Nat.card G : ℝ)⁻¹ * ∫ x, w ⟦x⟧ ∂μ := by
  rw [measure, integral_smul_measure, integral_map measurable_quotient_mk''.aemeasurable
    hw.aestronglyMeasurable, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]

theorem integrable_descend {μ : Measure X} {f : X → ℝ} (hf : Measurable f)
    (hi : Integrable f μ) (h : ∀ g : G, ∀ x, f (g • x) = f x) :
    Integrable (descend G f h) (measure G μ) := by
  apply Integrable.smul_measure _ (ENNReal.inv_ne_top.mpr (by exact_mod_cast Nat.card_pos.ne'))
  exact (integrable_map_measure (measurable_descend G hf h).aestronglyMeasurable
    measurable_quotient_mk''.aemeasurable).mpr hi

open CategoryTheory GroupoidIntegral in
/-- Counting measure recovers the automorphism-weighted groupoid sum. -/
theorem counting [Fintype X] [MeasurableSingletonClass X]
    (w : Weight (ActionCategory G X)) :
    let f := fun x => (w (cl (ActionCategory.objEquiv G X x)) : ℝ)
    ∃ h : ∀ g : G, ∀ x, f (g • x) = f x,
      (∫ y, descend G f h y ∂measure G Measure.count) = (GroupoidIntegral.integral w : ℝ) := by
  intro f
  have h : ∀ g : G, ∀ x, f (g • x) = f x := by
    intro g x
    have a : ActionCategory.objEquiv G X x ⟶ ActionCategory.objEquiv G X (g • x) :=
      Functor.Elements.homMk g rfl
    simp [f, cl_eq.mpr ⟨a⟩]
  refine ⟨h, ?_⟩
  rw [integral G _ _ (measurable_descend G (measurable_of_finite _) h), integral_count,
    action_integral G X]
  simp [descend, f, one_div]

section Sheets
variable (H : Type*) [Group H]

/-- Each sheet has a distinct label. Only the first group factor moves labels. -/
@[instance_reducible] def sheetAction : MulAction (H × G) (H × X) where
  smul a x := (a.1 * x.1, a.2 • x.2)
  one_smul _ := Prod.ext (one_mul _) (one_smul _ _)
  mul_smul _ _ _ := Prod.ext (mul_assoc _ _ _) (mul_smul _ _ _)

attribute [local instance] sheetAction

/-- Forgetting the sheet preserves all stabilizer labels. -/
def sheetStabilizer (h : H) (x : X) :
    stabilizer (H × G) (h,x) ≃* stabilizer G x where
  toFun a := ⟨a.val.2, congrArg Prod.snd a.property⟩
  invFun g := ⟨(1,g.val), Prod.ext (one_mul _) g.property⟩
  left_inv a := by
    apply Subtype.ext
    exact Prod.ext (mul_right_cancel (show 1*h = a.val.1*h from
      (one_mul h).trans (congrArg Prod.fst a.property).symm)) rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

variable [MeasurableSpace H]

def sheetOrbits :
    orbitRel.Quotient (H × G) (H × X) ≃ᵐ orbitRel.Quotient G X where
  toFun := Quotient.lift (fun p : H × X => ⟦p.2⟧) (by
    intro p q hp
    obtain ⟨a,rfl⟩ := orbitRel_apply.mp hp
    exact Quotient.sound ⟨a.2,rfl⟩)
  invFun := Quotient.lift (fun x => ⟦((1 : H),x)⟧) (by
    intro x y hx
    obtain ⟨g,rfl⟩ := orbitRel_apply.mp hx
    exact Quotient.sound ⟨(1,g),Prod.ext (one_mul _) rfl⟩)
  left_inv p := Quotient.inductionOn p fun a =>
    Quotient.sound ⟨(a.1⁻¹,1),Prod.ext (inv_mul_cancel _) (one_smul _ _)⟩
  right_inv p := Quotient.inductionOn p fun _ => rfl
  measurable_toFun := measurable_from_quotient.mpr (measurable_quotient_mk''.comp measurable_snd)
  measurable_invFun := measurable_from_quotient.mpr
    (measurable_quotient_mk''.comp (measurable_const.prodMk measurable_id))

/-- The disjoint union measure gives each copy its original measure. -/
def copies (μ : Measure X) : Measure (H × X) :=
  Measure.sum fun h : H => μ.map (Prod.mk h)

variable [Fintype H]

omit [Finite G] in
/-- Translation permutes the copies. Thus the new presentation also has
an invariant measure when the original one does. -/
theorem copies_preserving [MeasurableSingletonClass H] (μ : Measure X)
    (hp : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ) (a : H × G) :
    MeasurePreserving (fun p : H × X => a • p) (copies H μ) (copies H μ) := by
  have hm : Measurable (fun p : H × X => a • p) :=
    ((measurable_of_finite (fun h => a.1 * h)).comp measurable_fst).prodMk
      ((hp a.2).measurable.comp measurable_snd)
  refine ⟨hm, ?_⟩
  rw [copies, Measure.map_sum hm.aemeasurable]
  ext s hs
  rw [Measure.sum_apply _ hs, Measure.sum_apply _ hs]
  rw [← (Equiv.mulLeft a.1).tsum_eq (fun h => μ.map (Prod.mk h) s)]
  apply tsum_congr
  intro h
  have hi (k : H) : Measurable (Prod.mk k : X → H × X) := measurable_const.prodMk measurable_id
  rw [Measure.map_map hm (hi h)]
  change μ.map (Prod.mk (a.1*h) ∘ (fun x : X => a.2 • x)) s = μ.map (Prod.mk (a.1*h)) s
  rw [← Measure.map_map (hi _) (hp a.2).measurable, (hp a.2).map_eq]

theorem sheet_measure (μ : Measure X) :
    (measure (H × G) (copies H μ)).map (sheetOrbits G H) = measure G μ := by
  have he := (sheetOrbits G H (X := X)).measurable
  ext s hs
  rw [Measure.map_apply he hs, measure, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply measurable_quotient_mk'' (he hs), copies,
    Measure.sum_apply _ (measurable_quotient_mk'' (he hs)), tsum_fintype,
    measure, Measure.smul_apply, smul_eq_mul, Measure.map_apply measurable_quotient_mk'' hs]
  have ha (h : H) := Measure.map_apply (μ := μ) (f := Prod.mk h)
    (measurable_const.prodMk measurable_id) (measurable_quotient_mk'' (he hs))
  simp_rw [ha]
  change _ * (∑ _ : H, μ (Quotient.mk'' ⁻¹' s)) = _
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_prod, Nat.card_eq_fintype_card,
    Nat.cast_mul, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
    mul_right_comm _ _ (Fintype.card H : ℝ≥0∞),
    ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (by simp), one_mul]

theorem sheet_integral (μ : Measure X) (w : orbitRel.Quotient G X → ℝ) :
    (∫ y, w (sheetOrbits G H y) ∂measure (H × G) (copies H μ)) =
      ∫ y, w y ∂measure G μ :=
  (show MeasurePreserving (sheetOrbits G H) _ _ from
    ⟨(sheetOrbits G H).measurable, sheet_measure G H μ⟩).integral_comp
      (sheetOrbits G H).measurableEmbedding w

end Sheets

section Free
variable (H : Type*) [Group H] [MeasurableSpace H] [Fintype H]

attribute [local instance] sheetAction

omit [MeasurableSpace X] [MeasurableSpace H] [Fintype H] in
theorem free_sheet {a : H × Unit} (p : H × X) (ha : a • p = p) : a = 1 :=
  Prod.ext (mul_right_cancel (show a.1 * p.1 = 1 * p.1 from
    (congrArg Prod.fst ha).trans (one_mul _).symm)) (Subsingleton.elim _ _)

/-- With a trivial base group, the quotient integral over free sheets
recovers the ordinary integral of any measurable function on the base. -/
theorem free_integral (μ : Measure X) (f : X → ℝ) (hf : Measurable f) :
    (∫ y, descend Unit f (fun g x => by cases g; rfl) (sheetOrbits Unit H y)
      ∂measure (H × Unit) (copies H μ)) = ∫ x, f x ∂μ := by
  rw [sheet_integral, integral Unit _ _ (measurable_descend Unit hf _)]
  simp [descend]

end Free
end SquareKit.FiniteQuotient
