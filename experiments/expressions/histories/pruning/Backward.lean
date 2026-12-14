import Mask

namespace HistoryBlocks
open Branches

structure Slice (n : Nat) where
  code : P n
  support : Mask

namespace Slice

def drop : Slice n := ⟨.fail, .none⟩
def seed (p : P n) (b : Bool) (d : Mask) : Slice n :=
  if d.get b then ⟨p, .all⟩ else drop

def combine (p q : Slice n) : Slice n :=
  ⟨choice p.code q.code, p.support.union q.support⟩

def test (i : Fin n) (p q : Slice n) : Slice n :=
  ⟨.branch i p.code q.code,
   if i.val = 0 then ⟨p.support.low, q.support.high⟩ else p.support.union q.support⟩

def load (i : Fin n) (d : Mask) : Slice n :=
  if d = Mask.all then ⟨.read i, .all⟩
  else test i (seed (.pure false) false d) (seed (.pure true) true d)

def follow (p : Slice n) (q : Slice (n+1)) : Slice n :=
  if q.support = Mask.none then drop else ⟨.seq p.code q.code, p.support⟩

def Sound (s : Slice n) :=
  ∀ (e : Bool → List Bool) v, s.support.get (newest v) = false → run e s.code v = []

theorem sound_drop : Sound (drop (n := n)) := fun _ _ _ => rfl

theorem sound_seed (p : P n) (b : Bool) (d : Mask) : Sound (seed p b d) := by
  unfold seed
  split
  · simp [Sound, Mask.all, Mask.get]
  · exact sound_drop

variable {p q : Slice n}

theorem sound_combine (a : Sound p) (b : Sound q) : Sound (p.combine q) := by
  intro e v h
  simp [combine, Mask.get_union] at h
  rw [combine, choice_run, a _ _ h.1, b _ _ h.2]
  rfl

theorem sound_test (i : Fin n) (a : Sound p) (b : Sound q) : Sound (test i p q) := by
  intro e v h
  simp only [test, run] at *
  by_cases hi : i.val = 0
  · have hv : newest v = v i := by
      unfold newest
      rw [dite_eq_left (lt_of_le_of_lt (Nat.zero_le _) i.isLt)]
      exact congrArg v (Fin.ext hi.symm)
    simp only [hi, ite_true, hv] at h
    cases he : v i
    · exact a _ _ (by simpa [hv, he, Mask.get] using h)
    · exact b _ _ (by simpa [hv, he, Mask.get] using h)
  · simp [hi, Mask.get_union] at h
    split
    · exact b _ _ h.2
    · exact a _ _ h.1

theorem sound_load (i : Fin n) (d : Mask) : Sound (load i d) := by
  unfold load
  split
  · simp [Sound, Mask.all, Mask.get]
  · exact sound_test _ (sound_seed _ _ _) (sound_seed _ _ _)

theorem sound_follow (q : Slice (n+1)) (a : Sound p) : Sound (follow p q) := by
  unfold follow
  split
  · exact sound_drop
  · intro e v h
    simp only [run, a e v h]
    rfl

end Slice

def prune : {n : Nat} → P n → Mask → Slice n
  | _, .fail, _ => .drop
  | _, .pure b, d => .seed (.pure b) b d
  | _, .emit b, d => .seed (.emit b) true d
  | _, .read i, d => .load i d
  | _, .alt p q, d => .combine (prune p d) (prune q d)
  | _, .branch i p q, d => .test i (prune p d) (prune q d)
  | _, .seq p q, d =>
    let body := prune q d
    Slice.follow (prune p body.support) body

theorem prune_sound (p : P n) (d : Mask) : (prune p d).Sound := by
  induction p generalizing d with
  | fail => exact Slice.sound_drop
  | pure | emit => exact Slice.sound_seed _ _ _
  | read => exact Slice.sound_load _ _
  | alt p q ih jh => exact Slice.sound_combine (ih d) (jh d)
  | branch i p q ih jh => exact Slice.sound_test i (ih d) (jh d)
  | seq p q ih _ => exact Slice.sound_follow (prune q d) (ih _)

end HistoryBlocks
