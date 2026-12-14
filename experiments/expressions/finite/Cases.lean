import Compare
import Lengths
import Principles

namespace Cut
open FactorModel AuthorText FreeMagma

example : rejects user_left user_swapped [false,true,false] = true := by decide +kernel
example : rejects user_left user_right [false,true,false] = false := by decide +kernel

-- A producer can choose a bad descriptor even for a false identity.
example : rejects user_left user_swapped [false] = false := by decide +kernel

example : rejects user_program user_captured [false,true,false,false,true] = true := by
  decide +kernel

example : project (window [1,2,1]) [99] = .zero := by decide +kernel

def common : Nat → Bool → FreeMagma Bool
  | 0, b => of b
  | n+1, b => of false * common n b

theorem common_word (n : Nat) (b : Bool) :
    word (common n b) = List.replicate n false ++ [b] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [common, word_fork, ih, List.replicate_succ]
    rfl

theorem far_apart (n : Nat) :
    rejects (common n true) (common n false) (List.replicate n false ++ [true]) = true := by
  rw [← common_word]
  apply decide_eq_true
  intro e
  have h := congrArg spell ((Identities.criterion _ _).mp ((detects _ _).mp e))
  change word (common n true) = word (common n false) at h
  rw [common_word, common_word, List.append_cancel_left_eq] at h
  contradiction

example : (∀ (X : Type) (p q : FreeMagma X),
    user_FiniteLaw X p q → Identities.Valid p q) ↔ Classifier := by
  rw [← all_alphabets]
  exact ⟨fun h X p q e => h X p q ((same_finite p q).mpr e),
    fun h X p q e => h X p q ((same_finite p q).mp e)⟩

def counts (s : List Bool) :=
  let xs := states (window s)
  (xs.length, xs.eraseDups.length, geometric s.eraseDups.length s.length + 1)

#eval counts (word user_left)
#eval counts (word user_program)
#eval counts (word (common 32 true))
#eval rejects (common 32 true) (common 32 false) (word (common 32 true))
#eval user_finiteVerdict Bool inferInstance (common 32 true) (common 32 false)
#eval (states (truncate (word user_program))).length

end Cut
