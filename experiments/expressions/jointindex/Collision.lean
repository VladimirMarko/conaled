import Candidates

namespace SquareKit.PendingIndex.Collision
open DependentPairTheoryTransport IndexTerm NativeBit.Reflection ContextualPacket

def a : Word := .var m

def left : Bool → Word
  | false => a
  | true => .successor a

def right : Bool → Word
  | false => a
  | true => .double a

def both (i : Bool) := if i then right else left

theorem ambiguous (i : Bool) : ¬ Function.Injective (fun t : IndexTerm Bool => t.act (both i)) := by
  intro inj
  cases i
  · have h := @inj (.var true) (.successor (.var false)) rfl
    cases h
  · have h := @inj (.var true) (.double (.var false)) rfl
    cases h

/-- Neither argument distinguishes the roots by non-overlap. But the prefix
needed to turn the first into the second differs between observations. -/
theorem resolves : Function.Injective (fun t : IndexTerm Bool => fun i => t.act (both i)) := by
  apply (separated_iff both).mp
  intro v t h
  have l := h false
  have r := h true
  cases v <;> cases t with
  | var b => cases b <;> simp [both, left, act, a, base] at l ⊢
  | successor t | double t => simp [both, left, right, act, a] at l r

def s : Sample Bool := ⟨left, .successor a⟩
def u : Sample Bool := ⟨right, .double a⟩

private theorem first : candidates [false,true] s [] =
    [.successor (.var false), .var true] := by rfl

private theorem second : candidates [false,true] u [] =
    [.double (.var false), .var true] := by rfl

private theorem unique_joint : candidates [false,true] s [u] = [.var true] := by rfl

private theorem impossible : candidates [false,true] s [⟨right, a⟩] = [] := by rfl

end SquareKit.PendingIndex.Collision
