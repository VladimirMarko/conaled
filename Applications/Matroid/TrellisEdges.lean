import Applications.Matroid.CodeFactorRank
import Applications.Matroid.TrellisPosition

/-! # Legal labelled branches, vertices and candidate bit trials -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FieldPlucker.CodeTrellis
open SyndromeDecoder TrellisOrder
variable {E : Type*} [Fintype E] {n r : ℕ} (e : Fin n ≃ E)
  (C : Submodule Bit (E → Bit))

/-- A label distinguishes parallel branches with the same endpoints. -/
abbrev Branch (T : CodeTrellis Bit n) (j : Fin n) :=
  {a : T.State j.castSucc × Bit × T.State j.succ // T.Edge j a.1 a.2.1 a.2.2}

def edges := ∑ j, Nat.card (Branch (canonical e C) j)
def vertices := ∑ i, Nat.card ((canonical e C).State i)

def rankAt (i : Fin (n+1)) := factorRank (CutDistance.matrix C (beforeCut e i))
def rankPeak := Finset.univ.sup (rankAt e C)
def rankSum := ∑ j : Fin n, rankAt e C j.castSucc

theorem rank_state (i : Fin (n+1)) :
    rankAt e C i = Nat.card ((canonical e C).State i) :=
  CutDistance.rank_eq _ _

theorem rankPeak_eq : rankPeak e C = 2 ^ orderWidth e C := by
  unfold rankPeak
  rw [show rankAt e C = _ from funext (rank_state e C)]
  exact (canonical_peak e C).trans (by rw [show Nat.card Bit = 2 by
    rw [Nat.card_eq_fintype_card]; exact ZMod.card 2])

theorem vertices_eq : vertices e C = rankSum e C + 1 := by
  unfold vertices rankSum
  rw [Fin.sum_univ_castSucc]
  simp_rw [rank_state]
  exact congrArg (_ + ·) (Nat.card_eq_one_iff_unique.mpr
    ⟨endpoints e C _ (.inr rfl),⟨codeState C _ 0⟩⟩)

theorem edge_bounds : rankSum e C ≤ edges e C ∧ edges e C ≤ 2 * rankSum e C := by
  let T := canonical e C
  have fin (i) : Finite (T.State i) := Finite.of_surjective _ (codeState_surjective C _)
  unfold edges rankSum
  rw [Finset.mul_sum]
  simp_rw [rank_state]
  constructor
  · refine Finset.sum_le_sum fun j _ => Nat.card_le_card_of_surjective
      (fun a : Branch T j => a.val.1) ?_
    intro s
    obtain ⟨x,rfl⟩ := codeState_surjective C (beforeCut e j.castSucc) s
    exact ⟨⟨(codeState C _ x,x.val (e j),codeState C _ x),word_path e C x j⟩,rfl⟩
  refine Finset.sum_le_sum fun j _ => ?_
  have hb : Nat.card Bit = 2 := by rw [Nat.card_eq_fintype_card]; exact ZMod.card 2
  refine le_trans ?_ (Nat.mul_le_mul_right _ hb.le)
  rw [← Nat.card_prod]
  apply Nat.card_le_card_of_injective (fun a : Branch T j => (a.val.2.1,a.val.1))
  rintro ⟨⟨s,b,t⟩,ht⟩ ⟨⟨s',b',t'⟩,ht'⟩ h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  exact Subtype.ext (congrArg (fun z => (s,b,z)) (deterministic e C j ht ht'))

variable (v : E → Fin r → Bit) (p : E ≃ Fin n)

theorem work_rank : work v p = 2 * rankSum p.symm (dependencySpace v) := by
  rw [work,← Fin.sum_univ_eq_sum_range (fun i => 2 * 2 ^ atCut v p i) n,
    rankSum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rank_state]
  change _ = 2 * Nat.card (CodeState (dependencySpace v) (prior p i.val))
  rw [Module.natCard_eq_pow_finrank (K := Bit),
    show Nat.card Bit = 2 by rw [Nat.card_eq_fintype_card]; exact ZMod.card 2]
  rfl

theorem work_vertices : work v p = 2 * (vertices p.symm (dependencySpace v) - 1) := by
  rw [vertices_eq,Nat.add_sub_cancel,work_rank]

end Applications.Matroid.FieldPlucker.CodeTrellis
