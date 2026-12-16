import Sections
import Examples.NativeBitWordOverlap

namespace SquareKit.PendingIndex
open DependentPairTheoryTransport ContextualPacket NativeBit.Semantics NativeBit.Reflection

private theorem unique_var (i : SingleV) : i = m := by
  rcases i with i | h
  · exact congrArg Sum.inl (Subsingleton.elim i 0)
  · exact h.elim

theorem unit (k : Word) : plug k (.var m) = k := by
  induction k with
  | var i => exact congrArg IndexTerm.var (unique_var i).symm
  | successor _ ih => exact congrArg IndexTerm.successor ih
  | double _ ih => exact congrArg IndexTerm.double ih

theorem assoc (k a b : Word) : plug (plug k a) b = plug k (plug a b) := by
  induction k with
  | var => rfl
  | successor _ ih => exact congrArg IndexTerm.successor ih
  | double _ ih => exact congrArg IndexTerm.double ih

theorem uniform_iff (f : Word → Word) :
    (∀ a b, plug (f a) b = f (plug a b)) ↔ ∀ a, f a = plug (f (.var m)) a := by
  constructor
  · exact fun h a => (h (.var m) a).symm
  · intro h a b
    rw [h a, assoc, ← h]

theorem via_act (k a : Word) : plug k a = k.act (fun _ => a) := by
  induction k with
  | var => rfl
  | successor _ ih => exact congrArg IndexTerm.successor ih
  | double _ ih => exact congrArg IndexTerm.double ih

theorem unique (a : Word) : Function.Injective (fun k => plug k a) := by
  intro x y e
  exact (IndexTerm.disjoint_iff (fun _ => True) (fun _ => a)).mp
    (fun i j _ _ _ => (unique_var i).trans (unique_var j).symm) x y trivial trivial
    ((via_act x a).symm.trans (e.trans (via_act y a)))

/-- Reconstruct from the number of outer operations, then check the whole expansion. -/
def outer : Nat → Word → Word
  | 0, _ | _, .var _ => .var m
  | i+1, .successor t => .successor (outer i t)
  | i+1, .double t => .double (outer i t)

def recover (a w : Word) : Option Word :=
  let k := outer (w.depth - a.depth) w
  if code (plug k a) = code w then some k else none

theorem peel (k a : Word) : outer k.depth (plug k a) = k := by
  induction k with
  | var i => exact congrArg IndexTerm.var (unique_var i).symm
  | successor _ ih => exact congrArg IndexTerm.successor ih
  | double _ ih => exact congrArg IndexTerm.double ih

theorem recover_iff (a w k : Word) : recover a w = some k ↔ plug k a = w := by
  constructor
  · unfold recover
    dsimp
    split
    · rename_i e
      intro h
      cases Option.some.inj h
      exact separates e
    · simp
  · rintro rfl
    have h : (plug k a).depth = a.depth + k.depth := by
      rw [via_act, IndexTerm.act_depth]
    simp [recover, h, peel]
