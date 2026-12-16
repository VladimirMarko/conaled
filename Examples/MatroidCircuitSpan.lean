import Applications.Matroid.BinaryDimension
import Examples.MatroidBinary

/-! # Dimension tests on degenerate and nonbinary matroids -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidCircuitSpan
open Applications.Matroid Applications.Matroid.Binary Module MatroidBinary

theorem rank_zero {E : Type*} [Finite E] (M : _root_.Matroid E)
    (h : M.eRank.toNat = 0) : finrank (ZMod 2) (circuitSpan M) = M.E.ncard := by
  simpa [h] using (even_iff_finrank M).mp (zero_rank M h)

theorem pair_dimension :
    let M := pair.native pair_strong.weak
    M.IsLoop 2 ∧ finrank (ZMod 2) (circuitSpan M) = 2 := by
  refine ⟨pair_loop,?_⟩
  simpa [Nat.card_eq_fintype_card] using!
    finrank_native (StrongCoefficientMatroid.mk pair pair_strong)

def one : PluckerCoordinates (ZMod 2) Bool 1 :=
  PluckerCoordinates.rankOne (fun i ↦ if i then 1 else 0) ⟨true,by simp⟩

theorem one_strong : one.Strong := one.strong_of_rank_le_one le_rfl

theorem coloop_dimension :
    let M := one.native one_strong.weak
    M.IsColoop true ∧ finrank (ZMod 2) (circuitSpan M) = 1 := by
  constructor
  · rw [_root_.Matroid.isColoop_iff_forall_mem_isBase]
    intro B hb
    rw [PluckerCoordinates.native_isBase,one,PluckerCoordinates.rankOne_isBase] at hb
    obtain ⟨b,hb,rfl⟩ := hb
    cases b <;> simp_all
  simpa [Nat.card_eq_fintype_card] using!
    finrank_native (StrongCoefficientMatroid.mk one one_strong)

local instance : Fact (2 ≤ 3) := ⟨by decide⟩

theorem four_excess :
    let M := four.native four_weak
    M.E.ncard - M.eRank.toNat < finrank (ZMod 2) (circuitSpan M) := by
  apply Nat.lt_of_le_of_ne (corank_le_finrank _)
  intro he
  obtain ⟨C,K,hc,hk,h⟩ := odd_intersection
  have hp := even_of_finrank he.symm C K hc hk
  rw [h,Nat.even_iff] at hp
  contradiction

theorem odd_for_every_basis :
    let M := four.native four_weak
    ∀ B, M.IsBase B → ∃ C, M.IsCircuit C ∧ ∃ f ∈ B, Odd (C ∩ M.fundCocircuit f B).ncard :=
  fun _ hb ↦ (excess_iff_odd hb).mp four_excess

end Examples.MatroidCircuitSpan
