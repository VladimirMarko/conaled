import Applications.Languages.Machines
import Orbit
import PolicyTest
import Mathlib.Data.Fintype.Prod

namespace PolicySearch
open LanguageWitnesses IndexedCompositional

structure Monitor (I X : Type) extends LanguageDerivatives.Machine I X where
  start : X

variable {I X Y Z : Type} (a : Monitor I X) (b : Monitor I Y) (c : Monitor I Z)

def Monitor.answer (w : List I) := a.nullable (w.foldl a.next a.start)

theorem Monitor.answer_run (w : List I) : a.answer w = a.run a.start w := by
  suffices ∀ x, a.nullable (w.foldl a.next x) = a.run x w from this _
  intro x
  induction w generalizing x with
  | nil => rfl
  | cons i w ih => exact ih (a.next x i)

def joint : Monitor I (X × Y × Z) where
  start := (a.start,b.start,c.start)
  next s i := (a.next s.1 i,b.next s.2.1 i,c.next s.2.2 i)
  nullable s := !a.nullable s.1 || (b.nullable s.2.1 == c.nullable s.2.2)

theorem joint_ok (w : List I) :
    (joint a b c).answer w = true ↔
      (a.answer w = true → b.answer w = c.answer w) := by
  have run : w.foldl (joint a b c).next (joint a b c).start =
      (w.foldl a.next a.start,w.foldl b.next b.start,w.foldl c.next c.start) := by
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w i ih =>
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,ih]
      rfl
  unfold Monitor.answer
  rw [run]
  cases h : a.nullable (w.foldl a.next a.start) <;> simp [joint,h]

variable [Fintype I] [Fintype X] [Fintype Y] [Fintype Z]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

def agree := passes (joint a b c).next (joint a b c).start (joint a b c).nullable

theorem agree_iff :
    agree a b c = true ↔ ∀ w, a.answer w = true → b.answer w = c.answer w := by
  rw [agree, criterion]
  exact forall_congr' (joint_ok a b c)

open SquareKit.FiniteGeneration

def witness (is : Enumeration I) (xs : Enumeration (X × Y × Z)) (h : agree a b c = false) :
    {w // a.answer w = true ∧ b.answer w ≠ c.answer w} := by
  obtain ⟨w,bad⟩ := separate _ _ _ is xs h
  have e := mt (joint_ok a b c w).mpr (Bool.eq_false_iff.mp bad)
  exact ⟨w,not_imp.mp e⟩

end PolicySearch
