import Applications.Matroid.CodeTrellis
import Applications.Matroid.CodeConnectivity

/-! # Optimal state counts and the width of a fixed ordering -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FieldPlucker.CodeTrellis
open Module
variable {k E : Type*} [Field k] [Fintype E] {n : ℕ}
  (e : Fin n ≃ E) (C : Submodule k (E → k))

def cutDimension (i : Fin (n+1)) : ℕ :=
  let M := coordinateMatroid C
  let S := beforeCut e i
  (M.eRk S).toNat + (M.eRk Sᶜ).toNat - M.eRank.toNat

def orderWidth : ℕ := Finset.univ.sup (cutDimension e C)

theorem cutDimension_dual (i : Fin (n+1)) :
    cutDimension e (codeDual C) i = cutDimension e C i := by
  unfold cutDimension
  exact (finrank_codeState _ _).symm.trans
    ((finrank_codeState_dual C _).trans (finrank_codeState _ _))

theorem orderWidth_dual : orderWidth e (codeDual C) = orderWidth e C :=
  congrArg Finset.univ.sup (funext (cutDimension_dual e C))

theorem state_count (i : Fin (n+1)) :
    Nat.card ((canonical e C).State i) = Nat.card k ^ cutDimension e C i := by
  change Nat.card (CodeState C (beforeCut e i)) = _
  rw [Module.natCard_eq_pow_finrank (K := k),finrank_codeState]
  rfl

variable (T : CodeTrellis k n) [∀ i, Finite (T.State i)]

/-- Maximum number of vertices at one stage, counting only the
vertices in the trellis itself. Use on finite stages, since Nat.card
assigns zero to an infinite type. -/
def peak : ℕ := Finset.univ.sup (fun i ↦ Nat.card (T.State i))

theorem state_count_le (h : T.Presents e C) (i : Fin (n+1)) :
    Nat.card k ^ cutDimension e C i ≤ Nat.card (T.State i) := by
  obtain ⟨f⟩ := T.lower_bound e C h i
  rw [← state_count]
  exact Nat.card_le_card_of_injective f f.injective

theorem canonical_peak [Finite k] : (canonical e C).peak = Nat.card k ^ orderWidth e C := by
  obtain ⟨i,hi,he⟩ := Finset.univ.exists_mem_eq_sup Finset.univ_nonempty (cutDimension e C)
  apply le_antisymm
  · apply Finset.sup_le
    intro j hj
    rw [state_count]
    exact Nat.pow_le_pow_right Nat.card_pos (Finset.le_sup hj)
  rw [orderWidth,he,← state_count]
  exact Finset.le_sup (f := fun i ↦ Nat.card ((canonical e C).State i)) hi

theorem optimal (h : T.Presents e C) : (canonical e C).peak ≤ T.peak := by
  apply Finset.sup_le
  intro i hi
  rw [state_count]
  exact (state_count_le e C T h i).trans (Finset.le_sup (f := fun j ↦ Nat.card (T.State j)) hi)

end Applications.Matroid.FieldPlucker.CodeTrellis
