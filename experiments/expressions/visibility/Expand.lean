import PulseTest
import Mathlib.Data.Fintype.Option
import Examples.UnaryFailure

namespace PolicySearch
open PrefixTrial LanguageWitnesses SquareKit.FiniteGeneration

abbrev wider (w : Bits) := U w ⊕ Evidence (2 ≤ w.length)

def gate : Monitor Bool (Option Bool) where
  start := none
  next
    | none, b => some (!b)
    | some _, _ => some true
  nullable q := q.getD true

private theorem stays (w : Bits) :
    w.foldl gate.next (some true) = some true := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem gate_ok (w : Bits) : gate.answer w = true ↔ Nonempty (wider w) := by
  have e : Nonempty (wider w) ↔ true ∉ w ∨ 2 ≤ w.length := by
    rw [← valid, recognizes]
    exact ⟨fun ⟨x⟩ => x.elim (fun p => .inl ⟨p⟩) (fun p => .inr p.proof),
      fun h => h.elim (fun ⟨p⟩ => ⟨.inl p⟩) (fun h => ⟨.inr ⟨h⟩⟩)⟩
  rw [e]
  rcases w with _ | ⟨b,_|⟨x,xs⟩⟩
  · simp [gate,Monitor.answer]
  · cases b <;> simp [gate,Monitor.answer]
  · change gate.nullable (xs.foldl gate.next (some true)) = true ↔ _
    rw [stays]
    simp [gate]

def words (n : Nat) : WitnessTrie wider n :=
  WitnessTrie.tabulate fun w h =>
    if e : 2 ≤ w.length then .yes (.inr ⟨e⟩) else
      match (parsed n).lookup w h with
      | .yes p => .yes (.inl p)
      | .no k => .no (Sum.elim k (fun r => e r.proof))

theorem changed : agree gate pulse sticky = false := by
  apply Bool.eq_false_iff.mpr
  intro e
  exact absurd ((agree_iff _ _ _).mp e [false,true] rfl) (by decide)

def bits : Enumeration Bool := ⟨[false,true],by decide⟩
def phases : Enumeration (Fin 3) := ⟨[0,1,2],by decide⟩
def masks : Enumeration (Option Bool) := ⟨[none,some false,some true],by decide⟩

def found := witness gate pulse sticky bits
  (UnaryBody.product masks (UnaryBody.product phases phases)) changed

#eval found.val

theorem exposed :
    (pulse.tag (words found.val.length)).lookup found.val le_rfl ≠
    (sticky.tag (words found.val.length)).lookup found.val le_rfl :=
  separates gate pulse sticky gate_ok _ found.property _ _

private theorem retry :
    gate.answer [true] = false ∧ gate.answer [true,false] = true := by decide

end PolicySearch
