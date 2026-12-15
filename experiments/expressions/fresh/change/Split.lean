import Starter
open Starter

namespace Alternative

def split : Word → Option (Word × Word)
  | [] => none
  | true :: t => some ([], t)
  | false :: t => (split t).map fun p => (false :: p.1, p.2)

def scan : Word → Word → Option (Word × Word)
  | [], _ => none
  | true :: t, acc => some (acc.reverse, t)
  | false :: t, acc => scan t (false :: acc)

theorem scan_eq (w acc : Word) :
    scan w acc = (split w).map fun p => (acc.reverse ++ p.1, p.2) := by
  induction w generalizing acc with
  | nil => rfl
  | cons h t ih =>
    cases h with
    | true => simp [scan, split]
    | false =>
      rw [scan, ih, split]
      cases split t <;> simp

theorem scan_nil (w : Word) : scan w [] = split w := by
  rw [scan_eq]
  cases split w <;> rfl

theorem split_none (w : Word) : split w = none ↔ true ∉ w := by
  induction w with
  | nil => simp [split]
  | cons h t ih => cases h <;> simp [split, ih]

theorem split_first (a b : Word) (h : true ∉ a) :
    split (a ++ true :: b) = some (a,b) := by
  induction a with
  | nil => rfl
  | cons u t ih =>
    cases u with
    | true => simp at h
    | false =>
      simp at h
      simp [split, ih h]

theorem later_delimiter :
    scan [false,true,true,false] [] = some ([false], [true,false]) :=
  (scan_nil _).trans (split_first [false] [true,false] (by decide))

end Alternative
