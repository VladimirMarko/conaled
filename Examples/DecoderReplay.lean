import Examples.DecoderDemand

namespace PacketTransfer
open Applications.Matroid ColumnReduction FieldPlucker SyndromeDecoder TrellisOrder

variable {E : Type} [Fintype E] {n r : ℕ} (layout : E ≃ Fin n)
  (v : E → Fin r → Bit) (fee : E → Bit → ℤ)

theorem replay {xs ys : List E} (hd : (xs ++ ys).Nodup) (hc : ∀ e, e ∈ xs ++ ys) :
    let table := ((prepare layout v (xs ++ ys)).take xs.length).foldl (step fee) [initial]
    let answer := (decode layout v fee (xs ++ ys)).get ∘ layout
    {z | ∃ x ∈ table, x.syndrome.get = z} = live v fee xs ys ∧
      (∀ x ∈ table, score v fee xs x.syndrome.get = ↑x.score) ∧
      answer ∈ dependencySpace v ∧
      score v fee (xs ++ ys) 0 = ↑(∑ i, fee i (answer i)) ∧
      ∀ y ∈ dependencySpace v, (∑ i, fee i (answer i)) ≤ ∑ i, fee i (y i) := by
  obtain ⟨support,keys⟩ := pruned layout v fee hd hc
  obtain ⟨valid,winning⟩ := witness layout v fee hd hc
  refine ⟨support,keys,valid,winning,?_⟩
  intro y hy
  apply WithTop.coe_le_coe.mp
  rw [← winning]
  apply (score_le v fee hd 0 _).mpr
  refine ⟨y,?_,(price_full fee hd hc y).le⟩
  rw [contribution,show labels (xs ++ ys) = Set.univ by ext; simp [hc],Set.indicator_univ]
  exact hy

open Examples.MatroidBlockOrder
def fixed := List.finRange 17

theorem exact_price :
    let answer := (decode p columns (disagreement noise) fixed).get
    hammingDist noise answer = 1 := by
  have h := replay p columns (disagreement noise)
    (xs := fixed.take 6) (ys := fixed.drop 6)
    (by rw [List.take_append_drop]; exact List.nodup_finRange _) (by simp [fixed])
  simp only [List.take_append_drop] at h
  obtain ⟨_,_,valid,_,best⟩ := h
  have e := best twin twin_ok
  rw [disagreement_sum,disagreement_sum,hammingDist_comm twin,tied.1] at e
  intro answer
  refine le_antisymm ?_ (least _ valid)
  rw [hammingDist_comm]
  exact_mod_cast e

end PacketTransfer
