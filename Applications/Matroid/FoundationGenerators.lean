import Applications.Matroid.ExchangeLoop

/-! # Generation of the fixed units by signs and cross ratios -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.StrongFoundation
open Coefficients Set Quadrangles PluckerBand.Realization ExchangeNormalization
variable {E G : Type*} [Finite E] {M : _root_.Matroid E}
  {i : Fin M.eRank.toNat → E} (hE : M.E = univ) (hi : i ∈ bases M)
  (L : BasisListing M M.eRank.toNat)

local notation "A" => UniversalIdyll hE hi

/-- The sign and just the quadrangles with all six bases. -/
def generators : Set Aˣ :=
  insert (signUnit A) (quadrangleRatio hE hi L '' {Q | Q.Nondegenerate})

/-- After killing the generators, every observation of units factors
through label degree. The label weights need not be unique. -/
theorem factors [CommGroup G] (π : Aˣ →* G) (h : generators hE hi L ⊆ π.ker) :
    ∃ t : E → G, ∀ u, π u = character t (labelDegree hE hi u) := by
  have hs : π (signUnit A) = 1 := h (mem_insert _ _)
  have hb : Balanced M (π ∘ listedUnit hE hi L) := by
    apply (BasisQuadrangle.balanced_iff _).mpr
    intro Q
    rw [← Q.map_ratio]
    by_cases hn : Q.Nondegenerate
    · exact h (.inr ⟨Q,hn,rfl⟩)
    exact degenerate_ratio hE hi L π hs Q hn
  obtain ⟨k,t,ht⟩ := integrate.mp hb
  have eval {j} (hj : j ∈ bases M) :
      π (basisUnit hE hi hj) = k * labelProduct t (range j) :=
    (listedUnit_map hE hi L π hs hj).trans (ht _ hj)
  have hk := eval hi
  rw [basisUnit_self,map_one] at hk
  refine ⟨t,fun u ↦ ?_⟩
  induction u using universal_unit_induction hE hi with
  | one => simp
  | sign => rw [hs,labelDegree_sign,map_one]
  | basis j hj =>
    rw [eval hj,character_basis,eq_comm,div_eq_iff_eq_mul,mul_right_comm,← hk,one_mul]
  | mul ha hb => rw [map_mul,map_mul,map_mul,ha,hb]
  | inv ha => rw [map_inv,map_inv,map_inv,ha]

theorem degree_kernel :
    (labelDegree hE hi).ker = Subgroup.closure (generators hE hi L) := by
  apply le_antisymm
  · let S := Subgroup.closure (generators hE hi L)
    let π := QuotientGroup.mk' S
    obtain ⟨t,ht⟩ := factors hE hi L π (by
      rw [show π.ker = S from QuotientGroup.ker_mk' S]
      exact Subgroup.subset_closure)
    intro u hu
    change labelDegree hE hi u = 1 at hu
    apply (QuotientGroup.eq_one_iff u (N := S)).mp
    change π u = 1
    rw [ht,hu,map_one]
  rw [Subgroup.closure_le]
  rintro _ (rfl | ⟨Q,_,rfl⟩)
  · exact labelDegree_sign hE hi
  exact ratio_degree hE hi L Q

/-- This is multiplicative generation. The foundation still carries
the full induced null predicate. -/
theorem generated_by_ratios (c : Choice M M.eRank.toNat) :
    (inclusion hE hi c).onUnits.range = Subgroup.closure (generators hE hi L) :=
  (units_range hE hi c).trans (degree_kernel hE hi L)

/-- No multiplier other than a sign occurs at a degenerate quadrangle. -/
theorem degenerate_sign (Q : BasisQuadrangle M) (h : ¬ Q.Nondegenerate) :
    quadrangleRatio hE hi L Q = 1 ∨ quadrangleRatio hE hi L Q = signUnit A := by
  have hs : signUnit A * signUnit A = 1 := Units.ext Tract.epsilon_mul_self
  let S : Subgroup Aˣ :=
    { carrier := {u | u = 1 ∨ u = signUnit A}
      one_mem' := .inl rfl
      mul_mem' := by
        rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp [hs]
      inv_mem' := by
        rintro _ (rfl | rfl)
        · exact .inl inv_one
        exact .inr (inv_eq_of_mul_eq_one_right hs) }
  exact (QuotientGroup.eq_one_iff _ (N := S)).mp
    (degenerate_ratio hE hi L (QuotientGroup.mk' S)
      ((QuotientGroup.eq_one_iff _ (N := S)).mpr (show signUnit A ∈ S from .inr rfl)) Q h)

/-- Allowing all closed label paths gives exactly the same subgroup
as allowing just two-step loops at nondegenerate quadrangles. -/
theorem generated_by_loops (c : Choice M M.eRank.toNat) :
    (inclusion hE hi c).onUnits.range = Subgroup.closure
      (insert (signUnit A) {u | ∃ (x : E) (p : Path M x x), loopUnit hE hi L p = u}) := by
  apply le_antisymm
  · rw [generated_by_ratios hE hi L c]
    apply Subgroup.closure_mono
    rintro _ (rfl | ⟨Q,_,rfl⟩)
    · exact .inl rfl
    exact .inr ⟨_,Q.loop,(ratio_loop hE hi L Q).symm⟩
  rw [units_range,Subgroup.closure_le]
  rintro _ (rfl | ⟨_,p,rfl⟩)
  · exact labelDegree_sign hE hi
  exact loopUnit_degree hE hi L p

end Applications.Matroid.StrongFoundation
