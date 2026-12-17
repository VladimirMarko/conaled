import Affine

set_option autoImplicit false
set_option warningAsError true
namespace StreamBlocks.Pull
open FirstOrderCompiler

structure Offer where
  left : Counter
  right : Counter
  post : Fn two two

def Offer.base (k : Offer) : Pipeline two two :=
  ⟨k.left.rich,k.right.rich,k.post⟩

def Offer.selected (k : Offer) :=
  optimize k.base k.left.select.2 k.right.select.2

theorem Offer.ideal_eq (k : Offer) :
    Progress.Sequence.meaning (generate k.selected).step (generate k.selected).beginAt =
      k.base.ideal :=
  small_sequence k.base k.left.select.2 k.right.select.2

def multiples (p : Nat) (limit : Option Nat := none) : Demand :=
  ⟨limit.map (fun n => .prim .lt (.pair (.var .here) (num n))),
    .prim .rem (.pair (.var .here) (num p))⟩

def twin (p : Nat) (limit : Option Nat := none) : Counter :=
  ⟨(0,0),⟨0,1,0⟩,⟨1,0,1⟩,multiples p limit⟩

def rapid (p : Nat) : Counter :=
  ⟨(0,0),⟨0,1,1⟩,⟨2,0,1⟩,multiples p⟩

def keep : Fn two two := .var .here

def combine : Fn two two :=
  .pair (.prim .add keep) (.snd keep)

def baseline (limit : Option Nat := none) : Offer :=
  ⟨twin 2,twin 3 limit,keep⟩

def mixed : Offer := ⟨rapid 2,twin 3,combine⟩

def repeated : Offer := ⟨twin 2,twin 2,keep⟩

theorem refuse (p : Nat) (f : Nat → Nat)
    (h : ∀ z, f (total z) = total (applyTo (rapid p).rich.update z)) : False := by
  have e := (rapid p).necessary f h
  exact absurd (show 0+2 = 1+0 from e) (by decide)

end StreamBlocks.Pull
