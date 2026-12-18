import Law
import General

set_option autoImplicit false
set_option warningAsError true

namespace Second
open Shelf Segment Projects.P_Route

/-- A type-correct reversal of the two handlers. -/
def wrong (s : Word) (f g : Part s → Part s) := user_link s g f

def prefixBit (x : Word) := false :: x
def suffixBit (x : Word) := x ++ [true]

theorem blind (s x y : Word) :
    let f := fun a => suffix s a (mark s [false])
    let g := fun a => suffix s (mark s [true]) a
    wrong s f g (mark s x) (mark s y) =
      user_link s f g (mark s x) (mark s y) := by
  intro f g
  have hf : Related s prefixBit f := fun a => beta_mark s a [false]
  have hg : Related s suffixBit g := fun a => beta_mark s [true] a
  exact (route s x y suffixBit prefixBit g f hg hf).trans
    (route s x y prefixBit suffixBit f g hf hg).symm

private theorem detects :
    let s := [false,true]
    let f := fun _ : Part s => mark s [true]
    let g := fun _ : Part s => mark s [false]
    (wrong s f g (mark s []) (mark s [])).observe ≠
      (user_link s f g (mark s []) (mark s [])).observe := by
  decide

/-- The old order is still right exactly in the original collision cases. -/
theorem stale (s x y : Word) :
    (alpha s (mark s x) (mark s y)).observe = read s (x ++ y) ↔
      y ++ x = x ++ y ∨
      (x ++ y ∉ (FactorModel.window s).words ∧ y ++ x ∉ (FactorModel.window s).words) := by
  rw [← carry_read]
  exact indistinguishable s x y

private theorem same_bit :
    (alpha [false] (mark [false] []) (mark [false] [false])).observe =
      read [false] [false] := by decide

private theorem stale_order :
    (alpha [false,true] (mark [false,true] [false]) (mark [false,true] [true])).observe ≠
      read [false,true] [false,true] := by decide

private theorem old_projection (s x : Word) : unbox (mark s x) = read s x := rfl

end Second
