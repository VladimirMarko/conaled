import Collision

namespace SquareKit.PendingIndex
open DependentPairTheoryTransport IndexTerm NativeBit.Reflection
variable {V : Type}

def Productive (k : IndexTerm V) :=
  ∀ f : V → Word, ∃ p, Nonempty (Payload (k.act f) p)

/-- Existence for every unary instance already forces a uniform choice
of a predecessor. The test assignment is the same variable everywhere. -/
theorem productive_iff (k : IndexTerm V) :
    Productive k ↔ ∃ r, k = .successor r := by
  constructor
  · intro all
    obtain ⟨r,h⟩ := (possible _).mp (all fun _ => .var m)
    cases k with
    | var | double => cases h
    | successor x => exact ⟨x,rfl⟩
  · rintro ⟨r,rfl⟩ f
    exact ⟨_,⟨designated (r.act f)⟩⟩

def ready : IndexTerm V → Bool
  | .successor _ => true
  | _ => false

theorem ready_iff (k : IndexTerm V) : ready k = true ↔ Productive k := by
  rw [productive_iff]
  cases k <;> simp [ready]

theorem check (vs : List V) (s : Sample V) (ss : List (Sample V)) (k : IndexTerm V) :
    k ∈ (candidates vs s ss).filter ready ↔
    (k.base ∈ vs ∧ ∀ u ∈ s :: ss, u.Accepts k) ∧ Productive k := by
  rw [List.mem_filter, candidates_iff, ready_iff]

namespace Collision

private theorem single_ready : (candidates [false,true] s []).filter ready =
    [.successor (.var false)] := by rfl

def y : Sample Bool := ⟨fun b => if b then .successor (.double a) else a,
  .successor (.double a)⟩

private theorem unique_but_unavailable :
    candidates [false,true] s [y] = [.var true] ∧
    (candidates [false,true] s [y]).filter ready = [] ∧
    (∃ p, Nonempty (Payload s.result p)) ∧ (∃ p, Nonempty (Payload y.result p)) :=
  ⟨rfl,rfl,⟨_,⟨designated a⟩⟩,⟨_,⟨designated (.double a)⟩⟩⟩

end Collision
end SquareKit.PendingIndex
