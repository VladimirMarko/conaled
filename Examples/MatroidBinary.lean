import Applications.Matroid.Binary
import Applications.Matroid.UniformObstruction

/-! # Binary recovery with degeneracies and an odd intersection -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidBinary
open Applications.Matroid Applications.Matroid.Coefficients FieldPlucker Binary
open PluckerCoordinates

theorem zero_rank {E : Type*} (M : _root_.Matroid E) [M.Finite] (h : M.eRank.toNat = 0) :
    EvenIntersections M := by
  rw [← coordinates_strong_iff]
  exact (coordinates M).strong_of_rank_le_one (by omega)

def pair : PluckerCoordinates (ZMod 2) (Fin 3) 1 :=
  rankOne (fun i ↦ if i = 2 then 0 else 1) ⟨0,by simp⟩

theorem pair_strong : pair.Strong := pair.strong_of_rank_le_one le_rfl

theorem pair_loop : (pair.native pair_strong.weak).IsLoop 2 := by
  unfold pair
  rw [rankOne_native_isLoop]
  simp

theorem pair_recovery :
    let M := pair.native pair_strong.weak
    ∃! W : RankSubspace (ZMod 2) (Fin 3) M.eRank.toNat, (ofSubspace W).native = M := by
  apply (unique_subspace_iff _ (pair.native_ground pair_strong.weak)).mpr
  exact (strong_iff_even (pair.native_isBase pair_strong.weak)).mp pair_strong

open CountingTract
local instance : Fact (2 ≤ 3) := ⟨by decide⟩

/-- All pairs are bases. Use a tract allowing three terms to obtain
the native matroid before testing binary realizability. -/
def four : PluckerCoordinates (Carrier 3) (Labels 1) 2 :=
  uniformOn _ epsilon_eq_one ⟨fun i ↦ Sum.inl i.castSucc,
    Sum.inl_injective.comp (Fin.castSucc_injective _)⟩

theorem four_full : four.FullSupport := uniformOn_full _ _

theorem four_weak : four.Weak := weak (m := 3) le_rfl four_full

theorem odd_intersection :
    let M := four.native four_weak
    ∃ C K, M.IsCircuit C ∧ M.IsCocircuit K ∧ (C ∩ K).ncard = 3 := by
  have hc := four_full.term_count (x := Sum.inl) (y := Sum.inr)
    Sum.inl_injective Sum.inr_injective
  rw [four.term_count_eq _ _ Sum.inl_injective,index_size] at hc
  have hn := Set.nonempty_of_ncard_ne_zero (show
      (four.termSupport Sum.inl Sum.inr).ncard ≠ 0 by omega)
  obtain ⟨C,K,hC,hK,he⟩ := termSupport_intersection
    (four.native_isBase four_weak) Sum.inl_injective hn
  exact ⟨C,K,hC,hK,he ▸ hc⟩

theorem no_binary_representation :
    let M := four.native four_weak
    ¬ ∃ W : RankSubspace (ZMod 2) (Labels 1) M.eRank.toNat, (ofSubspace W).native = M := by
  dsimp only
  intro h
  obtain ⟨C,K,hc,hk,he⟩ := odd_intersection
  have hp := (exists_subspace_iff _ (four.native_ground four_weak)).mp h C K hc hk
  rw [he,Nat.even_iff] at hp
  contradiction

end Examples.MatroidBinary
