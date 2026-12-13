import SquareKit.FiniteQuotientIntegral

/-! Comparison of normalized finite quotient measures through two principal anchors. -/
noncomputable section
namespace SquareKit.FiniteQuotient
open MeasureTheory MulAction
open scoped ENNReal

variable {G H P X Y : Type*} [Group G] [Group H]
  [MeasurableSpace P] [MeasurableSpace X] [MeasurableSpace Y]
  [MulAction G P] [MulAction H P] [MulAction G X] [MulAction H Y]

/-- A principal H-cover of X, equivariant for G. The section need only be measurable. -/
structure Anchor (G H P X : Type*) [Group G] [Group H] [MeasurableSpace P] [MeasurableSpace X]
    [MulAction G P] [MulAction H P] [MulAction G X] where
  proj : P → X
  measurable : Measurable proj
  lift : X → P
  measurable_lift : Measurable lift
  section_eq : Function.RightInverse lift proj
  equivariant : ∀ (g : G) p, proj (g • p) = g • proj p
  invariant : ∀ (h : H) p, proj (h • p) = proj p
  principal : ∀ p q, proj p = proj q → ∃! h : H, h • p = q

namespace Anchor
variable (a : Anchor G H P X) (b : Anchor H G P Y)

def forward : orbitRel.Quotient G X → orbitRel.Quotient H Y :=
  Quotient.lift (fun x => ⟦b.proj (a.lift x)⟧) (by
    intro x y h
    obtain ⟨g,rfl⟩ := orbitRel_apply.mp h
    obtain ⟨k,hk,_⟩ := a.principal (g • a.lift y) (a.lift (g • y)) (by
      rw [a.equivariant, a.section_eq, a.section_eq])
    exact Quotient.sound (orbitRel_apply.mpr ⟨k, by
      rw [← hk, b.equivariant, b.invariant]⟩))

theorem forward_proj (p : P) : a.forward b ⟦a.proj p⟧ = ⟦b.proj p⟧ := by
  obtain ⟨h,hh,_⟩ := a.principal p (a.lift (a.proj p)) (a.section_eq _).symm
  change (⟦b.proj (a.lift (a.proj p))⟧ : orbitRel.Quotient H Y) = _
  rw [← hh, b.equivariant]
  exact Quotient.sound (orbitRel_apply.mpr ⟨h,rfl⟩)

theorem left : Function.LeftInverse (b.forward a) (a.forward b) := by
  intro x
  induction x using Quotient.inductionOn with
  | _ x =>
    obtain ⟨p,rfl⟩ := a.section_eq.surjective x
    rw [forward_proj, forward_proj]

def orbits : orbitRel.Quotient G X ≃ᵐ orbitRel.Quotient H Y where
  toFun := a.forward b
  invFun := b.forward a
  left_inv := a.left b
  right_inv := b.left a
  measurable_toFun := measurable_from_quotient.mpr
    (measurable_quotient_mk''.comp (b.measurable.comp a.measurable_lift))
  measurable_invFun := measurable_from_quotient.mpr
    (measurable_quotient_mk''.comp (a.measurable.comp b.measurable_lift))


/-- The orbit space of X is a measurable double quotient of P. Its
universal property uses only the two actions and a measurable section. -/
theorem double_quotient {Z : Type*} [MeasurableSpace Z] (f : P → Z) (hf : Measurable f)
    (hg : ∀ (g : G) p, f (g • p) = f p) (hh : ∀ (h : H) p, f (h • p) = f p) :
    ∃! w : orbitRel.Quotient G X → Z, Measurable w ∧ ∀ p, w ⟦a.proj p⟧ = f p := by
  have he (p : P) : f (a.lift (a.proj p)) = f p := by
    obtain ⟨h,e,_⟩ := a.principal p _ (a.section_eq (a.proj p)).symm
    rw [← e, hh]
  have well : ∀ x y : X, orbitRel G X x y → f (a.lift x) = f (a.lift y) := by
    intro x y h
    obtain ⟨g,rfl⟩ := orbitRel_apply.mp h
    simpa only [a.equivariant, a.section_eq y] using (he (g • a.lift y)).trans (hg g _)
  refine ⟨Quotient.lift (f ∘ a.lift) well, ⟨measurable_from_quotient.mpr
    (hf.comp a.measurable_lift), he⟩, ?_⟩
  intro w hw
  funext z
  induction z using Quotient.inductionOn with
  | _ x =>
    obtain ⟨p,rfl⟩ := a.section_eq.surjective x
    exact (hw.2 p).trans (he p).symm

def downstairs [Finite H] (μ : Measure P) : Measure X :=
  (Nat.card H : ℝ≥0∞)⁻¹ • μ.map a.proj

/-- Invariance of the common measure under the residual action descends.
The comparison itself only uses pushforward, so it holds for every μ. -/
theorem downstairs_preserving [Finite H] (μ : Measure P) (g : G)
    (hp : MeasurePreserving (fun p : P => g • p) μ μ) :
    MeasurePreserving (fun x : X => g • x) (a.downstairs μ) (a.downstairs μ) := by
  have hm : Measurable (fun x : X => g • x) := by
    have e : (fun x : X => g • x) = a.proj ∘ (fun p : P => g • p) ∘ a.lift := by
      funext x
      simp only [Function.comp_apply, a.equivariant, a.section_eq x]
    exact e.symm ▸ a.measurable.comp (hp.measurable.comp a.measurable_lift)
  refine ⟨hm, ?_⟩
  have he : (fun x : X => g • x) ∘ a.proj = a.proj ∘ (fun p : P => g • p) :=
    funext fun p => (a.equivariant g p).symm
  rw [downstairs, Measure.map_smul _ hm.aemeasurable, Measure.map_map hm a.measurable,
    he, ← Measure.map_map a.measurable hp.measurable, hp.map_eq]

section Measure
variable [Finite G] [Finite H]

theorem common (μ : Measure P) :
    measure G (a.downstairs μ) =
      ((Nat.card G : ℝ≥0∞)⁻¹ * (Nat.card H : ℝ≥0∞)⁻¹) •
        μ.map ((Quotient.mk'' : X → orbitRel.Quotient G X) ∘ a.proj) := by
  rw [measure, downstairs, Measure.map_smul _ measurable_quotient_mk''.aemeasurable,
    Measure.map_map measurable_quotient_mk'' a.measurable,
    smul_smul]

theorem map_measure (μ : Measure P) :
    (measure G (a.downstairs μ)).map (a.orbits b) = measure H (b.downstairs μ) := by
  rw [common, common, Measure.map_smul _ (a.orbits b).measurable.aemeasurable,
    Measure.map_map (a.orbits b).measurable
    (measurable_quotient_mk''.comp a.measurable), mul_comm]
  congr 2
  funext p
  exact a.forward_proj b p

theorem corresponding (μ : Measure P) (w : orbitRel.Quotient H Y → ℝ) :
    (Integrable (w ∘ a.orbits b) (measure G (a.downstairs μ)) ↔
      Integrable w (measure H (b.downstairs μ))) ∧
    (∫ x, w (a.orbits b x) ∂measure G (a.downstairs μ)) =
      ∫ y, w y ∂measure H (b.downstairs μ) := by
  have h : MeasurePreserving (a.orbits b) (measure G (a.downstairs μ))
      (measure H (b.downstairs μ)) := ⟨(a.orbits b).measurable, a.map_measure b μ⟩
  exact ⟨h.integrable_comp_emb (a.orbits b).measurableEmbedding, h.integral_comp' w⟩

theorem upstairs (μ : Measure P) (w : orbitRel.Quotient G X → ℝ) (hw : Measurable w) :
    (∫ x, w x ∂measure G (a.downstairs μ)) =
      ((Nat.card G : ℝ) * Nat.card H)⁻¹ * ∫ p, w ⟦a.proj p⟧ ∂μ := by
  rw [common, integral_smul_measure,
    integral_map (measurable_quotient_mk''.comp a.measurable).aemeasurable
      hw.aestronglyMeasurable, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, smul_eq_mul, mul_inv]
  rfl

end Measure

/-- For fixed lifts, an arrow g on X determines the unique arrow h on Y
with matching target lift. This retains labels even at a fixed point. -/
theorem arrow (p q : P) (g : G) (hg : g • a.proj p = a.proj q) :
    ∃! h : H, h • (g • p) = q :=
  a.principal _ _ ((a.equivariant g p).trans hg)


def transfer (p q : P) (g : {g : G // g • a.proj p = a.proj q}) :
    {h : H // h • b.proj p = b.proj q} := by
  let h := (a.arrow p q g.val g.property).choose
  have e : h • (g.val • p) = q := (a.arrow p q g.val g.property).choose_spec.1
  exact ⟨h, by rw [← e, b.equivariant, b.invariant]⟩

theorem transfer_spec (p q : P) (g : {g : G // g • a.proj p = a.proj q}) :
    (a.transfer b p q g).val • (g.val • p) = q :=
  (a.arrow p q g.val g.property).choose_spec.1

variable [SMulCommClass G H P]

def arrows (p q : P) :
    {g : G // g • a.proj p = a.proj q} ≃ {h : H // h • b.proj p = b.proj q} where
  toFun := a.transfer b p q
  invFun := b.transfer a p q
  left_inv g := by
    apply Subtype.ext
    apply (b.arrow p q _ (a.transfer b p q g).property).unique
    · exact b.transfer_spec a p q _
    · rw [smul_comm]
      exact a.transfer_spec b p q g
  right_inv h := by
    apply Subtype.ext
    apply (a.arrow p q _ (b.transfer a p q h).property).unique
    · exact a.transfer_spec b p q _
    · rw [← smul_comm]
      exact b.transfer_spec a p q h

theorem arrows_id (p : P) :
    (a.arrows b p p ⟨1, one_smul _ _⟩).val = 1 := by
  apply (a.arrow p p 1 (one_smul _ _)).unique
  · exact a.transfer_spec b p p _
  · simp

theorem arrows_comp (p q r : P)
    (g : {g : G // g • a.proj p = a.proj q}) (k : {k : G // k • a.proj q = a.proj r}) :
    (a.arrows b p r ⟨k.val * g.val, by rw [mul_smul, g.property, k.property]⟩).val =
      (a.arrows b q r k).val * (a.arrows b p q g).val := by
  apply (a.arrow p r (k.val * g.val) (by rw [mul_smul, g.property, k.property])).unique
  · exact a.transfer_spec b p r _
  · rw [mul_smul, mul_smul, ← smul_comm k.val, show (a.arrows b p q g).val • (g.val • p) = q
      from a.transfer_spec b p q g]
    exact a.transfer_spec b q r k

end Anchor
end SquareKit.FiniteQuotient
