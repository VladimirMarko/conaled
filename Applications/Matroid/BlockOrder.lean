import Applications.Matroid.BlockCharge
import Applications.Matroid.TrellisOrder

/-! # Search over block orders, optimal among all label permutations -/
set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.TrellisOrder
open FieldPlucker ColumnReduction SubsetOrder
variable {E B k : Type*} [Field k] [DecidableEq k] [DecidableEq E] {n m r : ℕ}
  (p : E ≃ Fin n) (q : B ≃ Fin m) (parts : B → List E) (v : E → Fin r → k) (o : Objective)

/-- The table retains orders of classes. Expand the winning order
for the returned witness. Rank queries may inspect all original labels. -/
def optimizeBlocks : Entry E :=
  let all := (List.finRange n).map p.symm
  let dim := measured all v (orderedBasis v all).length
  let a := solve q (boundary parts o dim) (internal parts o dim)
  ⟨a.value,a.order.flatMap parts⟩

variable [Fintype E]

theorem optimizeBlocks_eq :
    let dim := dimension (dependencySpace v)
    let a := solve q (boundary parts o dim) (internal parts o dim)
    optimizeBlocks p q parts v o = ⟨a.value,a.order.flatMap parts⟩ := by
  have he : measured ((List.finRange n).map p.symm) v
      (orderedBasis v ((List.finRange n).map p.symm)).length = dimension (dependencySpace v) := by
    funext xs
    rw [measured_eq v _ (by simp [Equiv.symm_apply_eq])]
    unfold dimension
    rw [← rowSpace_orthogonal]
    exact (finrank_codeState_dual _ _).symm
  unfold optimizeBlocks
  simp only [he]

variable {tag : E → B} (hf : Fibres parts tag) (h : Mixed (dependencySpace v) tag)
include hf h

theorem blocks_optimal :
    Optimal (cost (dependencySpace v) o) (members p (2^n-1)) (optimizeBlocks p q parts v o) := by
  let C := dependencySpace v
  let a := solve q (boundary parts o (dimension C)) (internal parts o (dimension C))
  have ha : Optimal (blockStep parts o (dimension C)) (members q (2^m-1)) a := by
    apply solve_charged
    apply charges
    intro xs ys hp
    unfold dimension
    rw [show labels xs = labels ys from Set.ext fun _ => hp.mem_iff]
  have hn := ha.perm.nodup_iff.mpr (nodup q _)
  have he : a.value = price C o (a.order.flatMap parts) :=
    ha.exact_value.trans (block_score o C (split C tag h) hf _ hn)
  have group (xs : List E) (hp : xs.Perm (members p (2^n-1))) :
      ∃ bs, List.Perm bs (members q (2^m-1)) ∧ (bs.flatMap parts).Perm xs ∧
        price C o (bs.flatMap parts) ≤ price C o xs := by
    obtain ⟨bs,hb,hm,hp',hle⟩ := group_le C tag h parts hf.nodup hf.mem xs
      (hp.nodup_iff.mpr (nodup p _)) (fun x => hp.mem_iff.mpr (mem_full p x))
    refine ⟨bs,?_,hp',hle o⟩
    apply (List.perm_ext_iff_of_nodup hb (nodup q _)).mpr
    intro b
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (hf.nonempty b)
    exact iff_of_true ((hm b).mpr ⟨x,(hf.mem b x).mp hx⟩) (mem_full q b)
  rw [optimizeBlocks_eq]
  refine ⟨?_,he,?_⟩
  · obtain ⟨bs,hb,hp,_⟩ := group _ (.refl _)
    exact ((ha.perm.trans hb.symm).flatMap_right parts).trans hp
  intro xs hp
  obtain ⟨bs,hb,_,hle⟩ := group xs hp
  exact (ha.least bs hb).trans ((block_score o C (split C tag h) hf bs
    (hb.nodup_iff.mpr (nodup q _))).le.trans hle)

theorem blocks_eq : (optimizeBlocks p q parts v o).value = (optimize p v o).value := by
  have a := blocks_optimal p q parts v o hf h
  have b := optimal p v o
  exact le_antisymm ((a.least _ b.perm).trans_eq b.exact_value.symm)
    ((b.least _ a.perm).trans_eq a.exact_value.symm)

def blockPermutation : Fin n ≃ E :=
  let a := optimizeBlocks p q parts v o
  have ha := (blocks_optimal p q parts v o hf h).perm
  enumerate a.order (ha.length_eq.trans
    ((optimal p v o).perm.length_eq.symm.trans (length_order p v o)))
    (ha.nodup_iff.mpr (nodup p _)) (fun x => ha.mem_iff.mpr (mem_full p x))

theorem blockPermutation_order :
    List.ofFn (blockPermutation p q parts v o hf h) = (optimizeBlocks p q parts v o).order :=
  by unfold blockPermutation; apply ofFn_enumerate

end Applications.Matroid.TrellisOrder
