import Applications.Matroid.CircuitSpan

/-! # Detecting binary support by a dimension or one basis -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.Binary
open Set Module
variable {E : Type*} {M : _root_.Matroid E} {B C K : Set E} {e f : E}

/-- Using a common basis on both sides always gives even intersections.
This alone cannot detect binary representability. -/
theorem fundamental_even (hb : M.IsBase B) (he : e ∈ M.E \ B) (hf : f ∈ B) :
    Even (M.fundCircuit e B ∩ M.fundCocircuit f B).ncard := by
  have hne : e ≠ f := fun h ↦ he.2 (h.symm ▸ hf)
  have hs : M.fundCircuit e B ∩ M.fundCocircuit f B ⊆ {e,f} := by
    rintro z ⟨hc,hk⟩
    rcases M.fundCircuit_subset_insert e B hc with h | h
    · exact Or.inl h
    exact Or.inr ((M.fundCocircuit_subset_insert_compl f B hk).resolve_right fun h' ↦ h'.2 h)
  by_cases hn : (M.fundCircuit e B ∩ M.fundCocircuit f B).Nonempty
  · have ht := (hb.fundCircuit_isCircuit he.1 he.2).isCocircuit_inter_nontrivial
      (_root_.Matroid.fundCocircuit_isCocircuit hf hb) hn
    have hl := (one_lt_ncard ((show ({e,f} : Set E).Finite by simp).subset hs)).mpr ht
    have hu := ncard_le_ncard hs
    rw [ncard_pair hne] at hu
    rw [Nat.even_iff]
    omega
  rw [not_nonempty_iff_eq_empty.mp hn,ncard_empty]
  exact ⟨0,rfl⟩

variable [Finite E]

theorem even_of_finrank (h : finrank (ZMod 2) (circuitSpan M) = M.E.ncard - M.eRank.toNat) :
    EvenIntersections M := by
  let := Fintype.ofFinite E
  intro C K hc hk
  obtain ⟨f,hf⟩ := hk.nonempty
  obtain ⟨B,hb,hfb,rfl⟩ := exists_fundCocircuit hk hf
  have hs : circuitSpan M ≤
      ((dotProductBilin (ZMod 2) (ZMod 2)).flip
        ((M.fundCocircuit f B).indicator (1 : E → ZMod 2))).ker := by
    rw [← fundamental_span_eq hb h]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (dot_indicator_iff _ _).mpr (fundamental_even hb i.property hfb)
  exact (dot_indicator_iff _ _).mp (hs (indicator_mem hc))

omit [Finite E] in
private theorem vanish_off_ground {x : E → ZMod 2} (hx : x ∈ circuitSpan M)
    (he : e ∉ M.E) : x e = 0 := by
  have hs : circuitSpan M ≤ (LinearMap.proj e : (E → ZMod 2) →ₗ[ZMod 2] ZMod 2).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨C,hc,rfl⟩
    exact indicator_of_notMem (fun h ↦ he ((show M.IsCircuit C from hc).subset_ground h)) _
  exact hs hx

/-- Read the circuit span at the ground labels outside a chosen set. -/
def restrictComplement (M : _root_.Matroid E) (B : Set E) :
    circuitSpan M →ₗ[ZMod 2] (↥(M.E \ B) → ZMod 2) :=
  (LinearMap.funLeft (ZMod 2) (ZMod 2) Subtype.val).comp (circuitSpan M).subtype

/-- Under the one-basis test, a vector in the circuit span vanishing
off the basis also vanishes at each basis label. -/
theorem restriction_injective
    (h : ∀ C, M.IsCircuit C → ∀ f ∈ B, Even (C ∩ M.fundCocircuit f B).ncard) :
    Function.Injective (restrictComplement M B) := by
  let := Fintype.ofFinite E
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  apply Subtype.ext
  funext f
  have hoff (i : E) (hi : i ∉ B) : x.val i = 0 := by
    by_cases hg : i ∈ M.E
    · exact congrFun hx ⟨i,hg,hi⟩
    exact vanish_off_ground x.property hg
  by_cases hf : f ∈ B
  · have hs : circuitSpan M ≤
        ((dotProductBilin (ZMod 2) (ZMod 2)).flip
          ((M.fundCocircuit f B).indicator (1 : E → ZMod 2))).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨C,hc,rfl⟩
      exact (dot_indicator_iff _ _).mpr (h C hc f hf)
    have hd : dotProduct x.val ((M.fundCocircuit f B).indicator 1) = 0 := hs x.property
    rw [dotProduct,Finset.sum_eq_single f] at hd
    · simpa [M.mem_fundCocircuit] using hd
    · intro i _ hi
      by_cases hk : i ∈ M.fundCocircuit f B
      · rw [hoff i ((M.fundCocircuit_subset_insert_compl f B hk).resolve_left hi).2,zero_mul]
      simp [hk]
    · simp
  exact hoff f hf

theorem finrank_of_fundamental (hb : M.IsBase B)
    (h : ∀ C, M.IsCircuit C → ∀ f ∈ B, Even (C ∩ M.fundCocircuit f B).ncard) :
    finrank (ZMod 2) (circuitSpan M) = M.E.ncard - M.eRank.toNat := by
  let := Fintype.ofFinite ↥(M.E \ B)
  have hu := LinearMap.finrank_le_finrank_of_injective (restriction_injective h)
  rw [finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,ncard_sdiff hb.subset_ground,
    KrasnerRecovery.base_ncard M hb] at hu
  exact le_antisymm hu (corank_le_finrank M)

/-- Test every circuit against just the fundamental cocircuits of one basis. -/
theorem even_iff_fundamental (hb : M.IsBase B) :
    EvenIntersections M ↔
      ∀ C, M.IsCircuit C → ∀ f ∈ B, Even (C ∩ M.fundCocircuit f B).ncard :=
  ⟨fun h C hc _ hf ↦ h C _ hc (_root_.Matroid.fundCocircuit_isCocircuit hf hb),
    fun h ↦ even_of_finrank (finrank_of_fundamental hb h)⟩

theorem even_iff_finrank (M : _root_.Matroid E) :
    EvenIntersections M ↔ finrank (ZMod 2) (circuitSpan M) = M.E.ncard - M.eRank.toNat := by
  obtain ⟨B,hb⟩ := M.exists_isBase
  exact ⟨fun h ↦ finrank_of_fundamental hb ((even_iff_fundamental hb).mp h),even_of_finrank⟩

/-- Every basis reveals a failed parity check when the dimension is too large. -/
theorem excess_iff_odd (hb : M.IsBase B) :
    M.E.ncard - M.eRank.toNat < finrank (ZMod 2) (circuitSpan M) ↔
      ∃ C, M.IsCircuit C ∧ ∃ f ∈ B, Odd (C ∩ M.fundCocircuit f B).ncard := by
  have he := not_congr ((even_iff_finrank M).symm.trans (even_iff_fundamental hb))
  push Not at he
  rw [lt_iff_le_and_ne, and_iff_right (corank_le_finrank M),ne_comm]
  simpa only [Nat.not_even_iff_odd] using he

theorem exists_strong_iff_finrank (hE : M.E = univ) :
    (∃ P : StrongCoefficientMatroid (ZMod 2) E M.eRank.toNat, P.native = M) ↔
      finrank (ZMod 2) (circuitSpan M) = M.E.ncard - M.eRank.toNat :=
  (exists_strong_iff M hE).trans (even_iff_finrank M)

theorem finrank_native {r : ℕ} (P : StrongCoefficientMatroid (ZMod 2) E r) :
    finrank (ZMod 2) (circuitSpan P.native) = Nat.card E - r := by
  have hr := KrasnerRecovery.native_rank
    (StrongCoefficientMatroid.map (Coefficients.Krasner.support _) P)
  rw [StrongCoefficientMatroid.native_map] at hr
  rw [(even_iff_finrank _).mp (native_even P),hr,StrongCoefficientMatroid.native_ground,
    ncard_univ]

end Applications.Matroid.Binary
