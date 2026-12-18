import Applications.Matroid.RankProfiles
import Examples.MatroidTrellisProduct
import Mathlib.Tactic.NormNum

/-! # Separation for membership, separable distance and approximating ranks -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidContinuationRanks
open Applications.Matroid FieldPlucker TrellisOrder TrellisOrder.Cloud TrellisOrder.Cloud.Sparse
open SyndromeDecoder MatroidTrellisProduct
open scoped Classical

def MembershipProfiles {E : Type} [Fintype E] (C : Submodule Bit (E → Bit)) (w k : ℕ) :=
  (∀ (F : Type) [Field F], ProfileGap (fun S => (flatten S (codeTensor C F)).rank) w k) ∧
  ProfileGap (fun S => booleanRank (compatible C S)) w k ∧
  ProfileGap (fun S => nonnegativeRank (membershipMatrix (compatible C S) ℝ)) w k

def LossProfiles {E : Type} [Fintype E] (C : Submodule Bit (E → Bit)) (w k : ℕ) :=
  ∀ (a b : ∀ S : Set E, Loss (S → Bit)),
    let D := fun S => lossMatrix C S (a S) (b Sᶜ)
    ProfileGap (fun S => tropicalRank (D S)) w k ∧
    ProfileGap (fun S => minPlusRank (D S)) w k ∧
    ∀ δ ε : ℝ, (∀ S, (a S).GapAt δ) → (∀ S, (b S).GapAt δ) → 0 ≤ ε → ε < δ/2 →
      ProfileGap (fun S => approxRank (D S) tropicalRank ε) w k ∧
      ProfileGap (fun S => approxRank (D S) minPlusRank ε) w k

theorem separation (d k : ℕ) :
    ∃ (n : ℕ) (S : Finset (Vec n)),
      let C := dependencySpace (col S)
      Distances d C ∧ MembershipProfiles C n k ∧ LossProfiles C n k := by
  obtain ⟨n,S,h,_,_,g⟩ := simultaneous d (2*k)
  refine ⟨n,S,h,⟨fun F _ => g.profile _ (fun A => flatten_rank _ A F),
    g.profile _ (fun A => (continuationBlocks _ A).booleanRank_eq),
    g.profile _ (fun A => (continuationBlocks _ A).nonnegativeRank_eq)⟩,?_⟩
  intro a b D
  refine ⟨g.profile _ (fun A => (loss_ranks _ A (a A) (b Aᶜ)).1),
    g.profile _ (fun A => (loss_ranks _ A (a A) (b Aᶜ)).2),?_⟩
  intro δ ε ha hb h0 he
  exact ⟨g.profile _ (fun A => (approximate_ranks _ A (ha A) (hb Aᶜ) h0 he).1),
    g.profile _ (fun A => (approximate_ranks _ A (ha A) (hb Aᶜ) h0 he).2)⟩

theorem hamming_separation (d k : ℕ) {ε : ℝ} (h0 : 0 ≤ ε) (he : ε < 1/2) :
    ∃ (n : ℕ) (S : Finset (Vec n)),
      let C := dependencySpace (col S)
      Distances d C ∧ ProfileGap (fun A =>
        approxRank (fun x y => ↑(CutDistance.matrix C A x y)) minPlusRank ε) n k := by
  obtain ⟨n,S,h,_,hl⟩ := separation d k
  refine ⟨n,S,h,?_⟩
  have hh (A : Set S) : (sideHamming A).GapAt 1 := Loss.hamming_gap _ _
  have hm := ((hl sideHamming sideHamming).2.2 1 ε hh hh h0 he).2
  simp_rw [hamming_eq] at hm
  exact hm

/-- The two endpoint cuts, including the empty order when E is empty. -/
example {E : Type} [Fintype E] (C : Submodule Bit (E → Bit)) {n : ℕ} (e : Fin n ≃ E)
    (i : Fin (n+1)) (hi : i = 0 ∨ i = Fin.last n) :
    booleanRank (compatible C (beforeCut e i)) = 1 := by
  rw [(continuationBlocks _ _).booleanRank_eq]
  exact Nat.card_eq_one_iff_unique.mpr ⟨CodeTrellis.endpoints e C i hi,inferInstance⟩

/-- At the middle of the binary repetition code the distance to the
diagonal is one for unequal bits. A constant approximant suffices at 1/2. -/
def mismatch (x y : Fin 2) : ℝ := if x = y then 0 else 1

theorem sharp : 2 ≤ minPlusRank mismatch ∧ approxRank mismatch minPlusRank (1/2) ≤ 1 := by
  have h : TropicalMinor mismatch 2 := by
    refine ⟨Function.Embedding.refl _,Function.Embedding.refl _,fun σ hs => ?_⟩
    obtain ⟨i,hi⟩ : ∃ i, i ≠ σ i := by
      by_contra! he
      exact hs (Equiv.ext fun i => (he i).symm)
    apply Finset.sum_lt_sum
    · intro j _
      simp [mismatch]; split <;> norm_num
    exact ⟨i,Finset.mem_univ _,by simp [mismatch,hi]⟩
  let M := fun (_ _ : Fin 2) => (1/2 : ℝ)
  have he : Close mismatch (1/2) M := by
    intro i j; unfold M mismatch; split <;> norm_num
  have ht : RealTerms M 1 := by
    refine ⟨fun _ _ => ↑(1/2 : ℝ),fun _ _ => 0,fun x y => ⟨⟨0,by simp [M]⟩,?_⟩⟩
    rintro _ ⟨i,rfl⟩; simp [M]
  have hm : minPlusRank M ≤ 1 := Nat.sInf_le ht
  exact ⟨h.bounds.2,(Nat.sInf_le (s := minPlusRank '' {N | Close mismatch (1/2) N})
    ⟨M,he,rfl⟩).trans hm⟩

end Examples.MatroidContinuationRanks
