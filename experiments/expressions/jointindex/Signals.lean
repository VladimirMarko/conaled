import Uniform

namespace SquareKit.PendingIndex.Collision
open DependentPairTheoryTransport IndexTerm NativeBit.Reflection
open IndependentPacket

def low : Word := .successor before
def high : Word := .successor after
def forward (b : Bool) := if b then high else low
def reverse (b : Bool) := if b then low else high

private theorem identical_numbers (n : Nat) :
    key (forward false) n = key (forward true) n ∧
    key (reverse false) n = key (reverse true) n := by
  have e := same_run (.var m) n 0 (tail := []) ()
  rw [unit, unit, execute, execute] at e
  have h : key low n = key high n := congrArg (fun r => r.1.1) e
  exact ⟨h,h.symm⟩

def front : Sample Bool := ⟨forward, low⟩
def back : Sample Bool := ⟨reverse, high⟩

private theorem unique_syntax : candidates [false,true] front [back] = [.var false] := by rfl

def sound : Sample Bool := ⟨left, .successor s.result⟩
def changed : Sample Bool := ⟨right, .successor u.result⟩

private theorem chosen :
    (candidates [false,true] sound []).filter ready =
      [.successor (.successor (.var false)), .successor (.var true)] ∧
    (candidates [false,true] sound [changed]).filter ready = [.successor (.var true)] :=
  ⟨rfl,rfl⟩

end SquareKit.PendingIndex.Collision
