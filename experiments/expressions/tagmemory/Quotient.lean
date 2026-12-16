import Gaps

namespace PolicySearch.Gaps

variable {Z : Type} (q : Monitor Unit Z)

/-- Even allowing arbitrary new labels, a factor of the old state
    trajectory must respect every repeated state. -/
def Factor := ∀ i j, atTime tag i = atTime tag j → atTime q i = atTime q j

theorem factor_lower [Fintype Z] (ok : Covers grammar tag q) (factor : Factor q) :
    4 ≤ Fintype.card Z := by
  have diff := different q ok
  have h45 : atTime q 4 = atTime q 5 := factor 4 5 rfl
  have h23 : atTime q 2 ≠ atTime q 3 := fun h => diff (h.trans (propagate q h))
  have h12 : atTime q 1 ≠ atTime q 2 := fun h => h23 (propagate q h)
  have h01 : atTime q 0 ≠ atTime q 1 := fun h => h12 (propagate q h)
  have h13 : atTime q 1 ≠ atTime q 3 := fun h => diff (propagate q h)
  have h02 : atTime q 0 ≠ atTime q 2 := fun h => h13 (propagate q h)
  have h03 : atTime q 0 ≠ atTime q 3 :=
    fun h => diff ((propagate q (propagate q h)).trans h45.symm)
  rw [← Fintype.card_fin 4]
  apply Fintype.card_le_of_injective (fun i : Fin 4 => atTime q i.val)
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

def shorter := counter 3 fun n => n == 3

theorem works : Covers grammar tag shorter := (agree_iff ..).mp (by decide +kernel)

theorem saturated (k : Nat) (l : Nat → Bool) (n : Nat) :
    (atTime (counter k l) n).val = min n k := by
  induction n with
  | zero => simp [atTime,counter]
  | succ n ih =>
    rw [step]
    change min ((atTime (counter k l) n).val + 1) k = min (n+1) k
    omega

theorem factors : Factor shorter := by
  intro i j h
  have e := congrArg Fin.val h
  simp only [tag,saturated] at e
  apply Fin.ext
  simp only [shorter,saturated]
  omega

theorem split : ¬ Factor cycle := fun h => (by decide : atTime cycle 4 ≠ atTime cycle 5)
  (h 4 5 rfl)

end PolicySearch.Gaps
