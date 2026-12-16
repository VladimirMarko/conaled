import Bits

/-! Short-circuiting bounded observations. One budget unit is one
comparison of complete Boolean columns. Length is available at setup. -/
namespace Cut
open FactorModel FreeMagma Identities

abbrev Problem := FreeMagma Stream

inductive Hint where
  | length
  | column (n : Nat)
  deriving Repr, DecidableEq

def Hint.read : Hint → Stream → Bool
  | .length => fun _ => false
  | .column i => readBit i

def Hint.exhibit (h : Hint) (p : Problem) : Exhibit Stream :=
  ⟨h.read,(word p).map h.read⟩

def Hint.verify (h : Hint) (p q : Problem) := (h.exhibit p).check p q

theorem Hint.test {h : Hint} {p q : Problem}
    (diff : (word p).map h.read ≠ (word q).map h.read) : h.verify p q = true := by
  apply decide_eq_true
  unfold Exhibit.run
  rw [color,color]
  exact fun e => diff (FactorModel.reflect _ ((mem_factors _ _).mpr (List.infix_refl _)) e)

theorem verified {h : Hint} {p q : Problem} (ok : h.verify p q = true) :
    Counter p q ∧ ¬ Valid p q := check_sound ok

def diff (s t : List Stream) (i : Nat) :=
  decide (s.map (readBit i) ≠ t.map (readBit i))

def seek (s t : List Stream) : Nat → Nat → Option Nat
  | _, 0 => none
  | i, n+1 => if diff s t i then some i else seek s t (i+1) n

theorem missed {s t i n} :
    seek s t i n = none ↔ ∀ j, i ≤ j → j < i+n → diff s t j = false := by
  induction n generalizing i with
  | zero => simp [seek]; intros; omega
  | succ n ih =>
    rw [seek]
    split
    next yes =>
      exact iff_of_false (by simp) fun h => by
        have := h i le_rfl (by omega)
        simp [yes] at this
    next no =>
      rw [ih]
      constructor
      · intro all j lo hi
        by_cases h : j = i
        · subst j; exact Bool.eq_false_iff.mpr no
        exact all j (by omega) (by omega)
      · exact fun h j lo hi => h j (by omega) (by omega)

theorem found {s t i n j} (ok : seek s t i n = some j) :
    i ≤ j ∧ j < i+n ∧ diff s t j = true ∧ ∀ k, i ≤ k → k < j → diff s t k = false := by
  induction n generalizing i with
  | zero => contradiction
  | succ n ih =>
    rw [seek] at ok
    split at ok
    next yes => cases ok; exact ⟨le_rfl,by omega,yes,fun _ l h => by omega⟩
    next no =>
      obtain ⟨lo,hi,yes,prev⟩ := ih ok
      refine ⟨by omega,by omega,yes,?_⟩
      intro k a b
      by_cases h : k = i
      · subst k; exact Bool.eq_false_iff.mpr no
      exact prev k (by omega) b

end Cut
