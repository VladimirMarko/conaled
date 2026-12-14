import Trial
import Semantics
import Mathlib.Data.Fintype.EquivFin

namespace Cut
open FactorModel AuthorText SquareKit.Author Identities

theorem same_finite (p q : FreeMagma X) :
    user_FiniteLaw X p q ↔ FiniteAgreement p q := by
  constructor
  · intro h A _ _ enum full u
    exact h A (· * ·) mul_assoc inferInstance enum full u
  · intro h A f assoc test enum full u
    let _ : Semigroup A := { mul := f, mul_assoc := assoc }
    let _ : DecidableEq A := test
    exact h A enum full u

theorem same_verdict [DecidableEq X] (p q : FreeMagma X) :
    user_finiteVerdict X inferInstance p q = @decide (Valid p q) (solve p q) := by
  unfold user_finiteVerdict resultOf
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact (same_finite p q).trans (finite_iff p q)

/-- The decider uses equality of words. A separate consumer checks a
negative outcome by evaluating the two trees in a finite carrier. -/
theorem same_negative [DecidableEq X] (p q : FreeMagma X) :
    user_finiteVerdict X inferInstance p q = false ↔ ∃ s, rejects p q s = true := by
  rw [same_verdict, rejection]
  exact decide_eq_false_iff_not

/-- Switch to the ordinary mathlib notion of finite, without requiring
an alphabet equality test in the statement. -/
theorem finite_models (p q : FreeMagma X) :
    (∀ (A : Type) [Semigroup A] [Finite A] (u : X → A),
      FreeMagma.lift u p = FreeMagma.lift u q) ↔ Valid p q := by
  classical
  refine ⟨fun h => (finite_iff p q).mp ?_, fun h A _ _ => h A⟩
  intro A _ _ enum full u
  let _ := Fintype.ofList enum full
  exact h A u

theorem card_bound [DecidableEq X] (s : List X) :
    let _ := Fintype.ofList (states (window s)) (cover _)
    2 * Fintype.card (Cell (window s)) ≤ (s.length + 1) * (s.length + 2) + 2 := by
  rw [← size s]
  exact Nat.mul_le_mul_left _ (List.toFinset_card_le _)

theorem same_test [DecidableEq X] (p q : FreeMagma X) (s : FreeSemigroup X) :
    user_matchesAt X inferInstance p q s = false ↔ rejects p q (spell s) = true := by
  unfold user_matchesAt resultOf rejects
  rw [decide_eq_true_eq]
  exact decide_eq_false_iff_not

end Cut
