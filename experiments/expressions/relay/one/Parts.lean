import Summary

set_option autoImplicit false
set_option warningAsError true

namespace Shelf
open Segment

abbrev Part := Summary
abbrev mark := read
def alpha := carry
def beta := roll

/-- Bind the local value and retain it as the prefix of the child's output. -/
def frame (s : Word) (saved : Part s) (k : Part s → Part s) : Part s :=
  carry s saved (k saved)

def Related (s : Word) (f : Word → Word) (k : Part s → Part s) : Prop :=
  ∀ x, k (mark s x) = mark s (f x)

theorem frame_of_eq (s x : Word) (u : Part s) (k : Part s → Part s) (y : Word)
    (saved : u = mark s x) (h : k (mark s x) = mark s y) :
    frame s u k = mark s (x ++ y) := by
  subst u
  exact (congrArg (carry s (mark s x)) h).trans (carry_read s x y)

theorem frame_mark (s x : Word) (k : Part s → Part s) (y : Word)
    (h : k (mark s x) = mark s y) :
    frame s (mark s x) k = mark s (x ++ y) :=
  frame_of_eq s x _ k y rfl h

theorem alpha_mark (s a b : Word) :
    alpha s (mark s a) (mark s b) = mark s (a ++ b) := carry_read s a b

theorem beta_mark (s a b : Word) :
    beta s (mark s a) (mark s b) = mark s (b ++ a) := carry_read s b a

end Shelf
