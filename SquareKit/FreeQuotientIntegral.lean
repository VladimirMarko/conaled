import SquareKit.FiniteQuotientIntegral
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-! Ordinary integration on finite free quotients. A fundamental domain may
have overlaps on null sets. The Borel construction below is pointwise. -/
noncomputable section
namespace SquareKit.FiniteQuotient
open MeasureTheory MulAction Set
open scoped ENNReal Pointwise
variable (G : Type*) [Group G] [Finite G] {X : Type*} [MeasurableSpace X]
  [MulAction G X] [MeasurableConstSMul G X] {μ : Measure X}

/-- Select the least real label in each orbit. Freeness makes the translating
element unique as well as the representative. -/
theorem transversal [StandardBorelSpace X]
    (free : ∀ (x : X) (g h : G), g • x = h • x → g = h) :
    ∃ s : Set X, MeasurableSet s ∧ ∀ x, ∃! g : G, g • x ∈ s := by
  obtain ⟨f,hf⟩ := exists_measurableEmbedding_real X
  let := Fintype.ofFinite G
  refine ⟨⋂ g : G, {x | f x ≤ f (g • x)}, MeasurableSet.iInter fun g =>
    measurableSet_le hf.measurable (hf.measurable.comp (measurable_const_smul g)), ?_⟩
  intro x
  obtain ⟨g,_,hg⟩ := Finset.exists_min_image Finset.univ (fun g : G => f (g • x))
    Finset.univ_nonempty
  refine ⟨g, mem_iInter.mpr fun h => ?_, ?_⟩
  · simpa only [mem_ofPred_eq, mul_smul] using hg (h*g) (Finset.mem_univ _)
  · intro h hh
    apply free x h g
    apply hf.injective
    refine le_antisymm ?_ (hg h (Finset.mem_univ _))
    have he : f (h • x) ≤ f ((g * h⁻¹) • h • x) := mem_iInter.mp hh (g * h⁻¹)
    simpa [mul_smul] using he

variable [SMulInvariantMeasure G X μ] {s : Set X}

theorem fundamental_measure (h : IsFundamentalDomain G s μ) :
    measure G μ = (μ.restrict s).map (Quotient.mk'' : X → orbitRel.Quotient G X) := by
  ext t ht
  rw [measure, Measure.smul_apply, smul_eq_mul, Measure.map_apply measurable_quotient_mk'' ht,
    Measure.map_apply measurable_quotient_mk'' ht,
    Measure.restrict_apply (measurable_quotient_mk'' ht)]
  have hi (g : G) : g • (Quotient.mk'' ⁻¹' t) = Quotient.mk'' ⁻¹' t := by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem, mem_preimage, mem_preimage]
    have he : (⟦g⁻¹ • x⟧ : orbitRel.Quotient G X) = ⟦x⟧ :=
      Quotient.sound (orbitRel_apply.mpr ⟨g⁻¹,rfl⟩)
    exact iff_of_eq (congrArg (· ∈ t) he)
  rw [h.measure_eq_card_smul_of_smul_ae_eq_self _ (fun g => (hi g).eventuallyEq),
    nsmul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast Nat.card_pos.ne')
      (by simp), one_mul]

theorem domain_independent {t : Set X} (hs : IsFundamentalDomain G s μ)
    (ht : IsFundamentalDomain G t μ) :
    (μ.restrict s).map (Quotient.mk'' : X → orbitRel.Quotient G X) =
      (μ.restrict t).map Quotient.mk'' :=
  (fundamental_measure G hs).symm.trans (fundamental_measure G ht)

theorem fundamental_integral (h : IsFundamentalDomain G s μ)
    {w : orbitRel.Quotient G X → ℝ} (hw : Measurable w) :
    (Integrable w (measure G μ) ↔ IntegrableOn (w ∘ Quotient.mk'') s μ) ∧
    (∫ q, w q ∂measure G μ) = ∫ x in s, w ⟦x⟧ ∂μ := by
  rw [fundamental_measure G h]
  exact ⟨integrable_map_measure hw.aestronglyMeasurable measurable_quotient_mk''.aemeasurable,
    integral_map measurable_quotient_mk''.aemeasurable hw.aestronglyMeasurable⟩

/-- Compare a proposed base measure on a countable measurable partition.
On each piece one counts just the lift in the chosen fundamental domain. -/
theorem covering_measure (h : IsFundamentalDomain G s μ) {B : Type*} [MeasurableSpace B]
    (p : orbitRel.Quotient G X → B) (hp : Measurable p) (ν : Measure B)
    {ι : Type*} [Countable ι] (U : ι → Set B) (hm : ∀ i, MeasurableSet (U i))
    (hd : Pairwise (Function.onFun Disjoint U)) (hu : ⋃ i, U i = univ)
    (localMeasure : ∀ i, (μ.restrict (s ∩ (p ∘ Quotient.mk'') ⁻¹' U i)).map
      (p ∘ Quotient.mk'') = ν.restrict (U i)) :
    MeasurePreserving p (measure G μ) ν := by
  refine ⟨hp, ?_⟩
  rw [fundamental_measure G h, Measure.map_map hp measurable_quotient_mk'']
  have eq (ρ : Measure B) : ρ = Measure.sum fun i => ρ.restrict (U i) := by
    rw [← Measure.restrict_iUnion hd hm, hu, Measure.restrict_univ]
  refine (eq _).trans (Eq.trans ?_ (eq ν).symm)
  congr 1
  funext i
  rw [Measure.restrict_map (hp.comp measurable_quotient_mk'') (hm i),
    Measure.restrict_restrict ((hp.comp measurable_quotient_mk'') (hm i)), inter_comm]
  exact localMeasure i

end SquareKit.FiniteQuotient
