import SquareKit.FiniteQuotientComparison
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! The transitive G-set G/K and a point with isotropy K. -/
noncomputable section
namespace Examples.InductionComparison
open SquareKit.FiniteQuotient MeasureTheory MulAction MulOpposite
open scoped ENNReal

variable {G : Type} [Group G] [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    (K : Subgroup G) [MeasurableSpace (G ⧸ K)] [MeasurableSingletonClass (G ⧸ K)]

local instance right : MulAction Kᵐᵒᵖ G where
  smul h g := g * h.unop.val
  one_smul g := mul_one g
  mul_smul g h x := (mul_assoc x h.unop.val g.unop.val).symm

local instance commute : SMulCommClass G Kᵐᵒᵖ G where
  smul_comm g h x := (mul_assoc g x h.unop.val).symm

def cosets : Anchor G Kᵐᵒᵖ G (G ⧸ K) where
  proj := QuotientGroup.mk
  measurable := measurable_of_finite _
  lift := Quotient.out
  measurable_lift := measurable_of_finite _
  section_eq := Quotient.out_eq'
  equivariant _ _ := rfl
  invariant h x := by
    symm
    apply QuotientGroup.eq.mpr
    change x⁻¹ * (x * h.unop.val) ∈ K
    simp
  principal p q h := by
    refine ⟨op (⟨p⁻¹ * q, QuotientGroup.eq.mp h⟩ : K), mul_inv_cancel_left p q, ?_⟩
    intro k hk
    apply unop_injective
    apply Subtype.ext
    exact (inv_mul_eq_iff_eq_mul.mpr (show q = p * k.unop.val from hk.symm)).symm

def point : Anchor Kᵐᵒᵖ G G Unit where
  proj _ := ()
  measurable := measurable_const
  lift _ := 1
  measurable_lift := measurable_const
  section_eq _ := rfl
  equivariant _ _ := rfl
  invariant _ _ := rfl
  principal p q _ := by
    refine ⟨q * p⁻¹, inv_mul_cancel_right q p, ?_⟩
    intro g hg
    exact (eq_mul_inv_iff_mul_eq.mpr hg)

def labels (x : G) :
    {g : G // g • (cosets K).proj x = (cosets K).proj x} ≃ Kᵐᵒᵖ :=
  ((cosets K).arrows (point K) x x).trans (Equiv.subtypeUnivEquiv (fun _ => rfl))

local instance : Finite Kᵐᵒᵖ := Finite.of_equiv K opEquiv

theorem weight :
    (∫ _ : orbitRel.Quotient G (G ⧸ K), (1 : ℝ)
      ∂SquareKit.FiniteQuotient.measure G ((cosets K).downstairs Measure.count)) =
      (Nat.card K : ℝ)⁻¹ := by
  rw [Anchor.upstairs _ _ _ measurable_const, integral_count,
    ← Nat.card_congr (opEquiv : K ≃ Kᵐᵒᵖ)]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Nat.card_eq_fintype_card]
  have h : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem point_weight :
    (∫ _ : orbitRel.Quotient Kᵐᵒᵖ Unit, (1 : ℝ)
      ∂SquareKit.FiniteQuotient.measure Kᵐᵒᵖ ((point K).downstairs Measure.count)) =
      (Nat.card K : ℝ)⁻¹ :=
  ((cosets K).corresponding (point K) Measure.count (fun _ => (1 : ℝ))).2.symm.trans (weight K)

theorem wrong_density :
    (∫ _ : orbitRel.Quotient Kᵐᵒᵖ Unit, (1 : ℝ)
      ∂(2 : ℝ≥0∞) • SquareKit.FiniteQuotient.measure Kᵐᵒᵖ ((point K).downstairs Measure.count)) ≠
    (∫ _ : orbitRel.Quotient G (G ⧸ K), (1 : ℝ)
      ∂SquareKit.FiniteQuotient.measure G ((cosets K).downstairs Measure.count)) := by
  rw [integral_smul_measure, point_weight K, weight K, smul_eq_mul]
  have h : 0 < (Nat.card K : ℝ) := by exact_mod_cast Nat.card_pos
  norm_num
  linarith [inv_pos.mpr h]

namespace Three
abbrev S := Equiv.Perm (Fin 3)
abbrev H := stabilizer S (0 : Fin 3)

local instance : MeasurableSpace S := ⊤
local instance : MeasurableSingletonClass S := ⟨fun _ => trivial⟩
local instance : MeasurableSpace (S ⧸ H) := ⊤
local instance : MeasurableSingletonClass (S ⧸ H) := ⟨fun _ => trivial⟩

theorem size : Nat.card H = 2 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

theorem proper : H ≠ ⊤ := by
  intro h
  have eq := size
  rw [h, Nat.card_congr (Subgroup.topEquiv : (⊤ : Subgroup S) ≃* S).toEquiv,
    Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at eq
  contradiction

example : (∫ _ : orbitRel.Quotient S (S ⧸ H), (1 : ℝ)
    ∂SquareKit.FiniteQuotient.measure S ((cosets H).downstairs Measure.count)) = 1/2 := by
  rw [weight, size]
  norm_num

/-- Erasing the stabilizer of the point would give weight one. -/
example : (∫ _ : orbitRel.Quotient Hᵐᵒᵖ Unit, (1 : ℝ)
    ∂SquareKit.FiniteQuotient.measure Hᵐᵒᵖ ((point H).downstairs Measure.count)) ≠ 1 := by
  rw [point_weight, size]
  norm_num

end Three
end Examples.InductionComparison

namespace Examples.Sheets
open SquareKit.FiniteQuotient MeasureTheory MulAction
open scoped ENNReal
noncomputable section
variable {G H X : Type} [Group G] [Group H] [Fintype G] [Fintype H]
  [MeasurableSpace G] [MeasurableSpace H] [MeasurableSpace X]
  [MeasurableSingletonClass G] [MeasurableSingletonClass H] [MulAction G X]

attribute [local instance] sheetAction

local instance left : MulAction (H × G) ((H × G) × X) where
  smul a p := (a * p.1, p.2)
  one_smul _ := Prod.ext (one_mul _) rfl
  mul_smul _ _ _ := Prod.ext (mul_assoc _ _ _) rfl

local instance right : MulAction G ((H × G) × X) where
  smul g p := ((p.1.1,p.1.2*g⁻¹),g • p.2)
  one_smul p := Prod.ext (Prod.ext rfl (by change p.1.2 * (1 : G)⁻¹ = _; simp)) (one_smul _ _)
  mul_smul g h p := Prod.ext (Prod.ext rfl (by
    change p.1.2 * (g*h)⁻¹ = p.1.2*h⁻¹*g⁻¹
    simp [mul_assoc])) (mul_smul g h p.2)

local instance commute : SMulCommClass (H × G) G ((H × G) × X) where
  smul_comm _ _ _ := Prod.ext (Prod.ext rfl (mul_assoc _ _ _).symm) rfl

def base : Anchor G (H × G) ((H × G) × X) X where
  proj := Prod.snd
  measurable := measurable_snd
  lift x := (1,x)
  measurable_lift := measurable_const.prodMk measurable_id
  section_eq _ := rfl
  equivariant _ _ := rfl
  invariant _ _ := rfl
  principal p q h := by
    refine ⟨q.1 * p.1⁻¹, Prod.ext (inv_mul_cancel_right _ _) h, ?_⟩
    intro g hg
    exact eq_mul_inv_iff_mul_eq.mpr (congrArg Prod.fst hg)

def sheets (hm : ∀ g : G, Measurable (fun x : X => g • x)) :
    Anchor (H × G) G ((H × G) × X) (H × X) where
  proj p := (p.1.1,p.1.2 • p.2)
  measurable := by
    refine (measurable_fst.comp measurable_fst).prodMk ?_
    exact measurable_from_prod_countable_right fun a => hm a.2
  lift p := ((p.1,1),p.2)
  measurable_lift := (measurable_fst.prodMk measurable_const).prodMk measurable_snd
  section_eq _ := Prod.ext rfl (one_smul _ _)
  equivariant _ _ := Prod.ext rfl (mul_smul _ _ _)
  invariant g p := Prod.ext rfl (by
    change (p.1.2*g⁻¹) • (g • p.2) = p.1.2 • p.2
    simp [mul_smul])
  principal p q h := by
    have h₁ : p.1.1 = q.1.1 := (Prod.mk.inj h).1
    have h₂ : p.1.2 • p.2 = q.1.2 • q.2 := Prod.mk.inj h |>.2
    refine ⟨q.1.2⁻¹ * p.1.2, Prod.ext (Prod.ext h₁ ?_) ?_, ?_⟩
    · change p.1.2 * (q.1.2⁻¹ * p.1.2)⁻¹ = q.1.2
      simp
    · change (q.1.2⁻¹ * p.1.2) • p.2 = q.2
      rw [mul_smul, h₂, inv_smul_smul]
    · intro g hg
      have e : p.1.2 * g⁻¹ = q.1.2 := congrArg (fun z => z.1.2) hg
      rw [← e]
      group

variable (G H)

omit [MeasurableSingletonClass G] [MeasurableSingletonClass H] in
theorem base_copies (μ : Measure X) :
    (base (G := G) (H := H)).downstairs (copies (H × G) μ) = μ := by
  ext s hs
  rw [Anchor.downstairs, Measure.smul_apply, smul_eq_mul, Measure.map_apply base.measurable hs,
    copies, Measure.sum_apply _ (base.measurable hs), tsum_fintype]
  have hi (i : H × G) : Measurable (Prod.mk i : X → (H × G) × X) :=
    measurable_const.prodMk measurable_id
  have ht (i : H × G) : μ.map (Prod.mk i) (base.proj ⁻¹' s) = μ s :=
    Measure.map_apply (hi i) (measurable_snd hs)
  simp_rw [ht]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card,
    ← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _), one_mul]

variable {G}
theorem sheet_copies (μ : Measure X)
    (hp : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ) :
    (sheets (H := H) (fun g => (hp g).measurable)).downstairs (copies (H × G) μ) = copies H μ := by
  let a := sheets (H := H) (fun g => (hp g).measurable)
  have ht (i : H × G) : (μ.map (Prod.mk i)).map a.proj = μ.map (Prod.mk i.1) := by
    rw [Measure.map_map a.measurable (show Measurable (Prod.mk i : X → (H × G) × X) from
      measurable_const.prodMk measurable_id)]
    change μ.map (Prod.mk i.1 ∘ fun x : X => i.2 • x) = _
    rw [← Measure.map_map (show Measurable (Prod.mk i.1 : X → H × X) from
      measurable_const.prodMk measurable_id) (hp i.2).measurable,
      (hp i.2).map_eq]
  change a.downstairs _ = _
  rw [Anchor.downstairs, copies, Measure.map_sum a.measurable.aemeasurable]
  ext s hs
  rw [Measure.smul_apply, smul_eq_mul, Measure.sum_apply _ hs, tsum_fintype,
    Fintype.sum_prod_type, copies, Measure.sum_apply _ hs, tsum_fintype]
  simp_rw [ht, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, Nat.card_eq_fintype_card, ← mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (by simp), one_mul]

theorem recover (μ : Measure X)
    (hp : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ) :
    (SquareKit.FiniteQuotient.measure (H × G) (copies H μ)).map (sheetOrbits G H) =
      SquareKit.FiniteQuotient.measure G μ := by
  let a := sheets (H := H) (fun g => (hp g).measurable)
  have e : a.orbits base = sheetOrbits G H := by
    ext q
    induction q using Quotient.inductionOn with
    | _ x => rfl
  have h := a.map_measure base (copies (H × G) μ)
  rw [e, base_copies, show a.downstairs _ = _ from sheet_copies H μ hp] at h
  exact h

end
end Examples.Sheets
