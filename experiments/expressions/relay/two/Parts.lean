import Summary

set_option autoImplicit false
set_option warningAsError true

namespace Shelf
open Segment

structure Part (s : Word) where
  observe : Summary s

def unbox {s : Word} (p : Part s) : Summary s := p.observe

def mark (s w : Word) : Part s := ⟨read s w⟩

def suffix (s : Word) (x y : Part s) : Part s :=
  ⟨roll s x.observe y.observe⟩

def beta := suffix
def alpha := suffix

def frame (s : Word) (saved : Part s) (k : Part s → Part s) : Part s :=
  ⟨carry s saved.observe (k saved).observe⟩

def Related (s : Word) (f : Word → Word) (k : Part s → Part s) : Prop :=
  ∀ x, k (mark s x) = mark s (f x)

theorem frame_mark (s x : Word) (k : Part s → Part s) (y : Word)
    (h : k (mark s x) = mark s y) :
    frame s (mark s x) k = mark s (x ++ y) := by
  unfold frame
  rw [h]
  exact congrArg Part.mk (carry_read s x y)

theorem beta_mark (s a b : Word) :
    beta s (mark s a) (mark s b) = mark s (b ++ a) :=
  congrArg Part.mk (carry_read s b a)

theorem alpha_mark (s a b : Word) :
    alpha s (mark s a) (mark s b) = mark s (b ++ a) := beta_mark s a b

attribute [deprecated suffix (since := "2026-12-18")] beta

end Shelf
