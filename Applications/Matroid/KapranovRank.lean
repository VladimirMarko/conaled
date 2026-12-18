import Applications.Matroid.HahnLift
import Applications.Matroid.RankProfiles

/-! # Kapranov rank at a binary Hamming cut

Sheshadri v1 Theorem 1, using the minimum lift rank convention.
The binary code alphabet is independent of the lift coefficient field. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FieldPlucker
open SyndromeDecoder
open scoped Classical

variable {X Y : Type*} [Fintype Y] (K : Type*) [Field K]

def liftRanks (D : X → Y → ℝ) : Set ℕ :=
  {m | ∃ A : Matrix X Y (HahnSeries ℝ K), Lifts D A ∧ A.rank = m}

def kapranovRank (D : X → Y → ℝ) := sInf (liftRanks K D)

/-- Even in positive characteristic each finite real entry has a
monomial lift. The set defining the minimum is always inhabited. -/
theorem kapranovRank_mem (D : X → Y → ℝ) : kapranovRank K D ∈ liftRanks K D := by
  apply Nat.sInf_mem
  refine ⟨_,Matrix.of (fun x y => HahnSeries.single (D x y) (1 : K)),?_,rfl⟩
  intro x y
  exact HahnSeries.orderTop_single one_ne_zero

variable [Finite X] {R : X → Y → Prop} {n : ℕ} [NeZero n] (B : Blocks R n)
  {a : Loss X} {b : Loss Y} {δ : ℝ}

include B in
theorem loss_lift_lower (ha : a.GapAt δ) (hb : b.GapAt δ) (hd : 0 < δ)
    {A : Matrix X Y (HahnSeries ℝ K)} (h : Lifts (Loss.distance a b R) A) :
    n ≤ A.rank := by
  apply h.lower B.row B.col
  intro i j hij
  rw [Loss.zero a b ((B.diagonal i i).mpr rfl)]
  exact hd.trans_le (Loss.separated a b B (mt (B.diagonal i j).mp hij) ha hb)

include B in
theorem loss_lift_minimum [CharZero K] (ha : a.GapAt δ) (hb : b.GapAt δ) (hd : 0 < δ) :
    IsLeast (liftRanks K (Loss.distance a b R)) n := by
  obtain ⟨A,hA,h⟩ := RealTerms.lift K (Loss.terms a b B)
  refine ⟨⟨A,hA,le_antisymm h (loss_lift_lower K B ha hb hd hA)⟩,?_⟩
  rintro _ ⟨M,hM,rfl⟩
  exact loss_lift_lower K B ha hb hd hM

variable {E : Type*} [Fintype E] (C : Submodule Bit (E → Bit)) (S : Set E)

def hammingMatrix (x : S → Bit) (y : ↥(Sᶜ) → Bit) : ℝ := ↑(CutDistance.matrix C S x y)

theorem hamming_lifts [DecidableEq E] [CharZero K] :
    IsLeast (liftRanks K (hammingMatrix C S)) (Nat.card (CodeState C S)) := by
  let : NeZero (Nat.card (CodeState C S)) := ⟨(states_positive C S).ne'⟩
  have hg (A : Set E) : (sideHamming A).GapAt 1 := Loss.hamming_gap _ _
  have he : hammingMatrix C S = lossMatrix C S (sideHamming S) (sideHamming Sᶜ) :=
    (hamming_eq C S).symm
  rw [he]
  exact loss_lift_minimum K (continuationBlocks C S) (hg S) (hg Sᶜ) zero_lt_one

theorem kapranovRank_hamming [DecidableEq E] [CharZero K] :
    kapranovRank K (hammingMatrix C S) = Nat.card (CodeState C S) :=
  (hamming_lifts K C S).csInf_eq

end Applications.Matroid.FieldPlucker
