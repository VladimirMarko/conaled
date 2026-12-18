import Applications.Matroid.FourPointCensus

/-! # Small field controls for the scalar census -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidFourPointCensus
open Applications.Matroid.FourPoint

def counts (k : Type*) [Field k] [Fintype k] :=
  (Nat.card {a : k // fiberDegree a = 1}, Nat.card {a : k // fiberDegree a = 2},
    Nat.card {a : k // fiberDegree a = 3})

private theorem formula (k : Type*) [Field k] [Fintype k] :
    counts k = ((Nat.card k - 2 + 3 * swapCount k + 2 * cycleCount k) / 6,
      (Nat.card k - swapCount k) / 2, (Nat.card k + 1 - cycleCount k) / 3) := by
  rw [counts,← count_degree_one,← count_degree_two,← count_degree_three]
  simp

theorem binary : counts (ZMod 2) = (0,1,1) := by
  simp [formula,swapCount,cycleCount,show (2 : ZMod 2) = 0 by decide,
    show (3 : ZMod 2) ≠ 0 by decide]

theorem ternary : counts (ZMod 3) = (1,1,1) := by
  simp [formula,swapCount,cycleCount,show (2 : ZMod 3) ≠ 0 by decide,
    show (3 : ZMod 3) = 0 by decide]

local instance : Fintype (GaloisField 2 2) := Fintype.ofFinite _

theorem four : counts (GaloisField 2 2) = (1,2,1) := by
  have h2 : (2 : GaloisField 2 2) = 0 := CharTwo.two_eq_zero
  have h3 : (3 : GaloisField 2 2) ≠ 0 := by
    rw [show (3 : GaloisField 2 2) = 2 + 1 by norm_num,h2]
    simp
  simp [formula,-Nat.card_eq_fintype_card,GaloisField.card 2 2 (by decide),swapCount,cycleCount,h2,h3]

end Examples.MatroidFourPointCensus
