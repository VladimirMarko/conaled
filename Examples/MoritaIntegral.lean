import SquareKit.NativeMoritaIntegral
import SquareKit.FiniteQuotientComparison

/-! Recover the finite comparison and specialize the native identity law. -/
noncomputable section
namespace Examples.MoritaIntegral
open SquareKit SquareKit.EtaleIntegral MeasureTheory MulAction
open scoped ENNReal
section Finite
variable (G : Type) [Group G] [Finite G] {X : Type} [MeasurableSpace X] [MulAction G X]

def uniform : X → ℝ≥0∞ := fun _ => (Nat.card G : ℝ≥0∞)⁻¹

omit [MeasurableSpace X] in
theorem normalized : Normalized (Prod.snd : G × X → X) (fun p => p.1 • p.2) (uniform G) := by
  intro x
  let e : G ≃ {p : G × X // x = p.2} :=
    { toFun := fun g => ⟨(g,x),rfl⟩
      invFun := fun p => p.val.1
      left_inv := fun _ => rfl
      right_inv := fun p => Subtype.ext (Prod.ext rfl p.property) }
  let := Fintype.ofFinite G
  rw [total, ← e.tsum_eq, tsum_fintype]
  simp only [Function.comp_apply, uniform, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast (Nat.card_pos (α := G)).ne') (ENNReal.natCast_ne_top _)

theorem orbit_law (μ : Measure X) :
    (μ.withDensity (uniform G)).map (Quotient.mk'' : X → orbitRel.Quotient G X) =
      FiniteQuotient.measure G μ := by
  unfold uniform
  rw [withDensity_const, Measure.map_smul _ measurable_quotient_mk''.aemeasurable]
  rfl

variable {G} {H P Y : Type} [Group H] [Finite H] [MeasurableSpace P] [MeasurableSpace Y]
  [MulAction H Y] [MulAction G P] [MulAction H P]
  (a : FiniteQuotient.Anchor G H P X) (b : FiniteQuotient.Anchor H G P Y)

omit [Finite G] in
theorem downstairs (ρ : Measure P) :
    (ρ.withDensity (uniform H)).map a.proj = a.downstairs ρ := by
  unfold uniform
  rw [withDensity_const, Measure.map_smul _ a.measurable.aemeasurable]
  rfl

theorem finite_comparison (ρ : Measure P) :
    (((a.downstairs ρ).withDensity (uniform G)).map
      (Quotient.mk'' : X → orbitRel.Quotient G X)).map (a.orbits b) =
    ((b.downstairs ρ).withDensity (uniform H)).map
      (Quotient.mk'' : Y → orbitRel.Quotient H Y) := by
  rw [orbit_law, orbit_law, a.map_measure b]

end Finite

/-- Even when every group element fixes the point, each contributes to the sum. -/
theorem ineffective (G : Type) [Group G] [Finite G] :
    Normalized (Prod.snd : G × Unit → Unit) Prod.snd (uniform G) := by
  exact normalized G

open TopologicalSpace ManifoldRealization SmoothNativeGroupoid SmoothNativeBibundle.Tensor
open scoped Manifold ContDiff

variable {m : ℕ} {B C : Type}
  [TopologicalSpace B] [ChartedSpace (Space m) B] [IsManifold (modelWithCorners m) ∞ B]
  [TopologicalSpace C] [ChartedSpace (Space m) C] [IsManifold (modelWithCorners m) ∞ C]
  {G : Operations B C} [G.Laws] (SG : G.Geometry (n := m))
  [MeasurableSpace B] [BorelSpace B] [MeasurableSpace.CountablySeparated B]
  [MeasurableSpace C] [BorelSpace C] [SecondCountableTopology C]
  [StandardBorelSpace C]

omit [IsManifold (modelWithCorners m) ∞ B] [BorelSpace B] [MeasurableSpace.CountablySeparated B] in
theorem action_cutoff {G : Type} [Group G] [Finite G] [TopologicalSpace G]
    [DiscreteTopology G] [MulAction G B] :
    Cutoff (Action.operations (n := m) (G := G) (M := B)) (uniform G) :=
  ⟨measurable_const, normalized G⟩

theorem identity_integral {μ : Measure B} (h : Local G.source G.target μ μ)
    {c d : B → ℝ≥0∞} (hc : Cutoff G c) (hd : Cutoff G d)
    {f g : B → ℝ} (hg : Measurable g) (hi : ∀ u, g (G.source u) = g (G.target u))
    (matchObs : ∀ p, f ((identity G SG).right.projection p) =
      g ((identity G SG).right.anchor p)) :
    (Integrable f (μ.withDensity c) ↔ Integrable g (μ.withDensity d)) ∧
    (Integrable f (μ.withDensity c) →
      (∫ x, f x ∂μ.withDensity c) = ∫ x, g x ∂μ.withDensity d) := by
  rw [(identity_agree hi).mp matchObs]
  exact cutoff_integral h SG.source_etale.contMDiff.continuous.measurable
    SG.target_etale.contMDiff.continuous.measurable hc hd hg hi

section NativeFinite
open SmoothNativeBibundle

variable {n : ℕ} {O E L R : Type}
  [TopologicalSpace O] [ChartedSpace (Space n) O] [IsManifold (modelWithCorners n) ∞ O]
  [TopologicalSpace E] [ChartedSpace (Space m) E] [IsManifold (modelWithCorners m) ∞ E]
  [Group L] [Finite L] [TopologicalSpace L] [DiscreteTopology L] [MulAction L B]
  [Group R] [Finite R] [TopologicalSpace R] [DiscreteTopology R] [MulAction R O]
  [MulAction L E] [MulAction R E]
  [MeasurableSpace O] [BorelSpace O] [MeasurableSpace.CountablySeparated O]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [StandardBorelSpace E]

omit [IsManifold (modelWithCorners m) ∞ B] [IsManifold (modelWithCorners n) ∞ O]
  [IsManifold (modelWithCorners m) ∞ E] in
/-- On native finite action presentations both unweighted bases are
principal-cover pushforwards divided by the opposite group order.
The orbit comparison follows from the same bibundle. -/
theorem finite_bibundle
    {SL : (Action.operations (n := m) (G := L) (M := B)).Geometry (n := m)}
    {SR : (Action.operations (n := n) (G := R) (M := O)).Geometry (n := n)}
    (P : Bibundle (E := E) _ SL _ SR) (hP : P.LeftPrincipal)
    {μ : Measure B} {ν : Measure O} {ρ : Measure E}
    (ha : Pulls P.right.projection μ ρ) (hb : Pulls P.right.anchor ν ρ)
    (a : FiniteQuotient.Anchor L R E B) (b : FiniteQuotient.Anchor R L E O)
    (pa : a.proj = P.right.projection) (pb : b.proj = P.right.anchor) :
    a.downstairs ρ = μ ∧ b.downstairs ρ = ν ∧
      (FiniteQuotient.measure L (a.downstairs ρ)).map (a.orbits b) =
        FiniteQuotient.measure R (b.downstairs ρ) := by
  obtain ⟨hμ,hν⟩ := recover_bases P hP ha hb action_cutoff action_cutoff
  have ea : a.downstairs ρ = μ := by rw [← downstairs, pa]; exact hμ
  have eb : b.downstairs ρ = ν := by rw [← downstairs, pb]; exact hν
  refine ⟨ea,eb,?_⟩
  rw [ea, eb, ← orbit_law, ← orbit_law,
    Measure.map_map (a.orbits b).measurable measurable_quotient_mk'']
  apply bibundle_map P hP ha hb action_cutoff action_cutoff
    ((a.orbits b).measurable.comp measurable_quotient_mk'') measurable_quotient_mk''
  intro e
  rw [← pa, ← pb]
  exact a.forward_proj b e

end NativeFinite

section Composite
open SmoothNativeBibundle
variable {n k : ℕ} {O A V W E F : Type}
  [TopologicalSpace O] [ChartedSpace (Space n) O] [IsManifold (modelWithCorners n) ∞ O]
  [TopologicalSpace A] [ChartedSpace (Space n) A] [IsManifold (modelWithCorners n) ∞ A]
  [TopologicalSpace V] [ChartedSpace (Space k) V] [IsManifold (modelWithCorners k) ∞ V]
  [TopologicalSpace W] [ChartedSpace (Space k) W] [IsManifold (modelWithCorners k) ∞ W]
  [TopologicalSpace E] [ChartedSpace (Space m) E] [IsManifold (modelWithCorners m) ∞ E]
  [TopologicalSpace F] [ChartedSpace (Space n) F] [IsManifold (modelWithCorners n) ∞ F]
  (H : Operations O A) [H.Laws] (SH : H.Geometry (n := n))
  (K : Operations V W) [K.Laws] (SK : K.Geometry (n := k))
  (P : Bibundle (E := E) G SG H SH) (Q : Bibundle (E := F) H SH K SK)

  [MeasurableSpace O] [BorelSpace O] [MeasurableSpace.CountablySeparated O]
  [MeasurableSpace V] [BorelSpace V] [MeasurableSpace.CountablySeparated V]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [StandardBorelSpace E]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] [StandardBorelSpace F]

omit [MeasurableSpace C] [BorelSpace C] [SecondCountableTopology C] [StandardBorelSpace C] in
theorem composite_integral (hP : P.LeftPrincipal) (hQ : Q.LeftPrincipal)
    {μ : Measure B} {ν : Measure O} {ξ : Measure V} {ρ : Measure E} {σ : Measure F}
    {c : B → ℝ≥0∞} {d : O → ℝ≥0∞} {r : V → ℝ≥0∞}
    (ha : Pulls P.right.projection μ ρ) (hb : Pulls P.right.anchor ν ρ)
    (hi : Pulls Q.right.projection ν σ) (hj : Pulls Q.right.anchor ξ σ)
    (hc : Cutoff G c) (hd : Cutoff H d) (hr : Cutoff K r)
    {f : B → ℝ} {g : O → ℝ} {l : V → ℝ} (hf : Measurable f) (hl : Measurable l)
    (p : ∀ e, f (P.right.projection e) = g (P.right.anchor e))
    (q : ∀ t, g (Q.right.projection t) = l (Q.right.anchor t)) :
    (Integrable f (μ.withDensity c) ↔ Integrable l (ξ.withDensity r)) ∧
    (Integrable f (μ.withDensity c) →
      (∫ x, f x ∂μ.withDensity c) = ∫ x, l x ∂ξ.withDensity r) :=
  real_of_map hf hl (tensor_map P Q hP hQ ha hb hi hj hc hd hr hf hl (tensor_agree P Q p q))

end Composite
end Examples.MoritaIntegral
