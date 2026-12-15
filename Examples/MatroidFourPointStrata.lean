import Applications.Matroid.FourPointStrata
import Examples.MatroidFourPointInvariant

/-! # Examples of each four-point stabilizer size -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidFourPointStrata
open Applications.Matroid.FourPoint MatroidFourPoint MatroidFieldOrder Polynomial

theorem sizes_three : sizes three = (1,6) := by
  rw [sizes_eq]
  norm_num [Harmonic, Equianharmonic, three]

theorem sizes_minusOne : sizes minusOne = (2,3) := by
  rw [sizes_eq]
  norm_num [Harmonic, Equianharmonic, minusOne]

theorem ground_order_minusOne : Nat.card (groundStabilizer minusOne) = 8 := by
  rw [ground_order, show Nat.card (substitutionStabilizer minusOne) = 2 from congrArg Prod.fst sizes_minusOne]

/-- The two distinct roots of the fiber at zero each occur three times. -/
theorem binary_exceptional {K : Type*} [Field K] [CharP K 2] [IsAlgClosed K] :
    ∃ t : Parameter K, sizes t = (3,2) ∧ rootMultiplicity t.val (fiberPolynomial 0) = 3 := by
  obtain ⟨y,hy⟩ := (mem_range_unlabelledInvariant (0 : K)).mp (unlabelledInvariant_surjective _)
  obtain ⟨t,_,ht⟩ := (root_iff _ _).mp hy
  have h : sizes t = (3,2) := by
    rw [sizes_eq, ite_eq_right (no_harmonic t), ite_eq_left ((equianharmonic_iff t).mpr ht)]
  refine ⟨t,h,?_⟩
  have hm := multiplicity_eq_stabilizer t
  rw [ht] at hm
  exact hm.trans (congrArg Prod.fst h)

theorem binary_closure_triple_root : ∃ t : Parameter (AlgebraicClosure (ZMod 2)), sizes t = (3,2) ∧
    rootMultiplicity t.val (fiberPolynomial 0) = 3 := binary_exceptional

def exceptional : Parameter (ZMod 3) := ⟨2, by decide⟩

theorem sizes_exceptional : sizes exceptional = (6,1) := by
  have h : exceptional.val = -1 := by decide
  rw [sizes_eq, ite_eq_left (show Harmonic exceptional from Or.inl h),
    ite_eq_left ((equianharmonic_char_three _).mpr h)]

theorem splits_three : (fiberPolynomial (0 : ZMod 3)).Splits := by
  apply splits_of_root (y := exceptional.val)
  exact (root_iff _ _).mpr ⟨exceptional,rfl,
    (equianharmonic_iff _).mp ((equianharmonic_char_three _).mpr (by decide))⟩

end Examples.MatroidFourPointStrata
