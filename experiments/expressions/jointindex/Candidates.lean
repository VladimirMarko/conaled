import Joint
import Recover

namespace SquareKit.PendingIndex
open DependentPairTheoryTransport IndexTerm NativeBit.Reflection ContextualPacket

variable {V : Type}

/-- Keep the head operations and hide the parameter name. -/
def erase (t : IndexTerm V) : Word := t.act (fun _ => .var m)

def atRoot (v : V) (w : Word) : IndexTerm V := w.act (fun _ => .var v)

theorem restore (t : IndexTerm V) : atRoot t.base (erase t) = t := by
  induction t with
  | var => rfl
  | successor _ ih => exact congrArg IndexTerm.successor ih
  | double _ ih => exact congrArg IndexTerm.double ih

theorem raised (v : V) (w : Word) : (atRoot v w).base = v := by
  unfold atRoot
  induction w <;> simp [act, base, *]

theorem placed (t : IndexTerm V) (f : V → Word) :
    plug (erase t) (f t.base) = t.act f := by
  induction t with
  | var => rfl
  | successor _ ih => exact congrArg IndexTerm.successor ih
  | double _ ih => exact congrArg IndexTerm.double ih

theorem apply_root (f : V → Word) (v : V) (w : Word) :
    (atRoot v w).act f = plug w (f v) := by
  induction w with
  | var => rfl
  | successor _ ih => exact congrArg IndexTerm.successor ih
  | double _ ih => exact congrArg IndexTerm.double ih

structure Sample (V : Type) where
  arguments : V → Word
  result : Word

def Sample.Accepts (s : Sample V) (t : IndexTerm V) := t.act s.arguments = s.result

def agrees (t : IndexTerm V) (s : Sample V) :=
  decide (code (t.act s.arguments) = code s.result)

theorem agrees_iff (t : IndexTerm V) (s : Sample V) : agrees t s = true ↔ s.Accepts t := by
  simp only [agrees, decide_eq_true_eq, Sample.Accepts]
  exact ⟨fun h => separates h, congrArg _⟩

def attempt (s : Sample V) (v : V) :=
  (recover (s.arguments v) s.result).map (atRoot v)

theorem attempt_iff (s : Sample V) (v : V) (t : IndexTerm V) :
    attempt s v = some t ↔ t.base = v ∧ s.Accepts t := by
  simp only [attempt, Option.map_eq_some_iff, recover_iff]
  constructor
  · rintro ⟨w,h,rfl⟩
    exact ⟨raised v w, (apply_root s.arguments v w).trans h⟩
  · rintro ⟨rfl,h⟩
    exact ⟨erase t, (placed t s.arguments).trans h, restore t⟩

def candidates (vs : List V) (s : Sample V) (ss : List (Sample V)) : List (IndexTerm V) :=
  (vs.filterMap (attempt s)).filter fun t => ss.all (agrees t)

theorem candidates_iff (vs : List V) (s : Sample V) (ss : List (Sample V)) (t : IndexTerm V) :
    t ∈ candidates vs s ss ↔ t.base ∈ vs ∧ ∀ u ∈ s :: ss, u.Accepts t := by
  simp [candidates, List.mem_filterMap, attempt_iff, agrees_iff, and_assoc]

theorem distinct {vs : List V} (d : vs.Nodup) (s : Sample V) (ss : List (Sample V)) :
    (candidates vs s ss).Nodup := by
  apply List.Nodup.filter
  refine List.Nodup.filterMap ?_ d
  intro v u t hv hu
  exact ((attempt_iff s v t).mp hv).1.symm.trans ((attempt_iff s u t).mp hu).1

end SquareKit.PendingIndex
