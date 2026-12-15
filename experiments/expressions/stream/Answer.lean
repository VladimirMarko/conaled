import Applications.Languages.WitnessTrie
import Mathlib.Logic.Equiv.Defs

namespace LanguageWitnesses.WitnessTrie
universe u
variable {α : Type u} {P : Language α}

abbrev Answers (P : Language α) (n : Nat) := (w : List α) → w.length ≤ n → Decision (P w)

def tabulate : {P : Language α} → {n : Nat} → Answers P n → WitnessTrie P n
  | _, 0, q => .leaf (q [] (Nat.zero_le 0))
  | _, n+1, q => .node (q [] (Nat.zero_le _))
      (fun a => tabulate (P := derivative _ a) (n := n)
        (fun w h => q (a :: w) (Nat.succ_le_succ h)))

theorem lookup_tabulate {n : Nat} (q : Answers P n) (w : List α) (h : w.length ≤ n) :
    (tabulate q).lookup w h = q w h := by
  induction n generalizing P w with
  | zero => cases w with
    | nil => rfl
    | cons => exact False.elim (Nat.not_succ_le_zero _ h)
  | succ n ih => cases w with
    | nil => rfl
    | cons a w =>
      exact ih (P := derivative P a)
        (fun v hv => q (a :: v) (Nat.succ_le_succ hv)) w (Nat.le_of_succ_le_succ h)

def answersEquiv (P : Language α) (n : Nat) : WitnessTrie P n ≃ Answers P n where
  toFun := lookup
  invFun := tabulate
  left_inv t := ext_lookup _ _ (lookup_tabulate t.lookup)
  right_inv q := funext fun w => funext (lookup_tabulate q w)

end LanguageWitnesses.WitnessTrie
