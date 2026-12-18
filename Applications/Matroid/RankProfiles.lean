import Applications.Matroid.MembershipRanks
import Applications.Matroid.RobustRank
import Applications.Matroid.TrellisPrices

/-! # Transferring a trellis separation through a cut profile -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid
open FieldPlucker FieldPlucker.CodeTrellis SyndromeDecoder TrellisOrder
open scoped Classical
variable {E : Type*} [Fintype E] (C : Submodule Bit (E → Bit)) (S : Set E)

namespace FieldPlucker

theorem states_positive : 0 < Nat.card (CodeState C S) := by
  let := Finite.of_surjective _ (codeState_surjective C S)
  exact Nat.card_pos

def lossMatrix (a : Loss (S → Bit)) (b : Loss (↥(Sᶜ) → Bit)) :=
  Loss.distance a b (compatible C S)

theorem loss_ranks (a : Loss (S → Bit)) (b : Loss (↥(Sᶜ) → Bit)) :
    tropicalRank (lossMatrix C S a b) = Nat.card (CodeState C S) ∧
    minPlusRank (lossMatrix C S a b) = Nat.card (CodeState C S) := by
  let : NeZero (Nat.card (CodeState C S)) := ⟨(states_positive C S).ne'⟩
  exact Loss.ranks a b (continuationBlocks C S)

theorem approximate_ranks {a : Loss (S → Bit)} {b : Loss (↥(Sᶜ) → Bit)} {δ ε : ℝ}
    (ha : a.GapAt δ) (hb : b.GapAt δ) (h0 : 0 ≤ ε) (he : ε < δ/2) :
    approxRank (lossMatrix C S a b) tropicalRank ε = Nat.card (CodeState C S) ∧
    approxRank (lossMatrix C S a b) minPlusRank ε = Nat.card (CodeState C S) := by
  let : NeZero (Nat.card (CodeState C S)) := ⟨(states_positive C S).ne'⟩
  exact Loss.robust (continuationBlocks C S) ha hb h0 he

def sideHamming : Loss (S → Bit) := Loss.hamming _ _

theorem hamming_eq :
    lossMatrix C S (sideHamming S) (sideHamming Sᶜ) =
      fun x y => (CutDistance.matrix C S x y : ℝ) := by
  funext x y
  have hm := Loss.minimum (sideHamming S) (sideHamming Sᶜ)
    (R := compatible C S) ⟨_,_,(compatible_splice C S 0 0).mpr rfl⟩ x y
  have hn : ∃ c : C, CutDistance.half C S x c + CutDistance.half C Sᶜ y c =
      CutDistance.matrix C S x y := Nat.sInf_mem (Set.range_nonempty _)
  obtain ⟨c,hc⟩ := hn
  rw [← hc,Nat.cast_add]
  refine le_antisymm (hm.2 ⟨(_, _),(compatible_splice C S c c).mpr rfl,?_⟩) ?_
  · rfl
  obtain ⟨⟨u,v⟩,hu,he⟩ := hm.1
  obtain ⟨d,rfl,rfl⟩ := (compatible_iff C S u v).mp hu
  have h : CutDistance.matrix C S x y ≤ CutDistance.half C S x d + CutDistance.half C Sᶜ y d :=
    Nat.sInf_le ⟨d,rfl⟩
  rw [← Nat.cast_add,hc]
  refine (Nat.cast_le.mpr h).trans_eq ?_
  rw [Nat.cast_add]; exact he

end FieldPlucker

namespace TrellisOrder
/-- Include both endpoints in the peak and omit just the terminal cut
in the sum. Each order may choose its own witnesses at each cut. -/
def ProfileGap (ρ : Set E → ℕ) (w k : ℕ) :=
  DoubledGap (fun p : E ≃ Fin (Fintype.card E) =>
    Finset.univ.sup fun i => ρ (beforeCut p.symm i))
    (fun p => ∑ j : Fin (Fintype.card E), ρ (beforeCut p.symm j.castSucc)) (2^w) k

theorem Gap.profile {r w k : ℕ} {v : E → Fin r → Bit} (g : Gap v w (2*k))
    (ρ : Set E → ℕ) (h : ∀ S, ρ S = Nat.card (CodeState (dependencySpace v) S)) :
    ProfileGap ρ w k := by
  have hr (p : E ≃ Fin (Fintype.card E)) (i) :
      ρ (beforeCut p.symm i) = rankAt p.symm (dependencySpace v) i :=
    (h _).trans (rank_state _ _ _).symm
  unfold ProfileGap
  simp_rw [hr]
  exact g.ranks

end TrellisOrder
end Applications.Matroid
