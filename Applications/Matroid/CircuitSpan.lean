import Applications.Matroid.Binary

/-! # Binary indicator vectors of circuits and the corank bound -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.Binary
open Set Module
variable {E : Type*} (M : _root_.Matroid E)

/-- Binary linear combinations of circuit indicators, whether or not
the matroid has a binary representation. -/
def circuitSpan : Submodule (ZMod 2) (E → ZMod 2) :=
  Submodule.span _ ((fun C : Set E ↦ C.indicator 1) '' {C | M.IsCircuit C})

/-- The fundamental circuit vectors indexed by the labels off a basis. -/
def fundamentalVectors (B : Set E) (e : ↥(M.E \ B)) : E → ZMod 2 :=
  (M.fundCircuit e B).indicator 1

variable {M} {B C K : Set E}

theorem indicator_mem (hc : M.IsCircuit C) :
    C.indicator 1 ∈ circuitSpan M :=
  Submodule.subset_span ⟨C,hc,rfl⟩

theorem fundamental_le (hb : M.IsBase B) :
    Submodule.span (ZMod 2) (range (fundamentalVectors M B)) ≤ circuitSpan M := by
  apply Submodule.span_le.mpr
  rintro _ ⟨e,rfl⟩
  exact indicator_mem (hb.fundCircuit_isCircuit e.property.1 e.property.2)

theorem fundamental_independent [M.Finite] (B : Set E) :
    LinearIndependent (ZMod 2) (fundamentalVectors M B) := by
  classical
  let := (show (M.E \ B).Finite from M.ground_finite.sdiff).fintype
  rw [Fintype.linearIndependent_iff]
  intro g h i
  have hi := congrFun h i.val
  rw [Finset.sum_apply,Finset.sum_eq_single i] at hi
  · simpa [fundamentalVectors,M.mem_fundCircuit] using hi
  · intro j _ hji
    have hn : i.val ∉ M.fundCircuit j.val B := by
      intro hmem
      exact hji (Subtype.ext ((M.fundCircuit_subset_insert j.val B hmem).resolve_right
        i.property.2).symm)
    simp [fundamentalVectors,hn]
  · simp

theorem finrank_fundamental [M.Finite] (hb : M.IsBase B) :
    finrank (ZMod 2) (Submodule.span (ZMod 2) (range (fundamentalVectors M B))) =
      M.E.ncard - M.eRank.toNat := by
  classical
  let := (show (M.E \ B).Finite from M.ground_finite.sdiff).fintype
  rw [finrank_span_eq_card (fundamental_independent B),← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq,ncard_sdiff hb.subset_ground hb.finite,KrasnerRecovery.base_ncard M hb]

theorem corank_le_finrank [Finite E] (M : _root_.Matroid E) :
    M.E.ncard - M.eRank.toNat ≤ finrank (ZMod 2) (circuitSpan M) := by
  obtain ⟨B,hb⟩ := M.exists_isBase
  rw [← finrank_fundamental hb]
  exact Submodule.finrank_mono (fundamental_le hb)

theorem fundamental_span_eq [Finite E] (hb : M.IsBase B)
    (h : finrank (ZMod 2) (circuitSpan M) = M.E.ncard - M.eRank.toNat) :
    Submodule.span (ZMod 2) (range (fundamentalVectors M B)) = circuitSpan M :=
  Submodule.eq_of_le_of_finrank_le (fundamental_le hb) (by rw [finrank_fundamental hb,h])

theorem dot_indicator_iff [Fintype E] (C K : Set E) :
    dotProduct (C.indicator (1 : E → ZMod 2)) (K.indicator 1) = 0 ↔ Even (C ∩ K).ncard := by
  classical
  have he : dotProduct (C.indicator (1 : E → ZMod 2)) (K.indicator 1) =
      ∑ e : E, if e ∈ C ∩ K then (1 : ZMod 2) else 0 := by
    apply Finset.sum_congr rfl
    intro e _
    by_cases hc : e ∈ C <;> by_cases hk : e ∈ K <;> simp [hc,hk]
  have hs : (Finset.univ.filter (fun e ↦ e ∈ C ∩ K) : Set E) = C ∩ K := by
    ext
    simp
  rw [he,Finset.sum_boole,ZMod.natCast_eq_zero_iff_even,← ncard_coe_finset,hs]

end Applications.Matroid.Binary
