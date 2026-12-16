import Scan

namespace Cut

/-- No cursor is independent of its original ordered stream lists. -/
inductive Answer where
  | unknown (next : Nat)
  | witness (hint : Hint)
  deriving Repr, DecidableEq

def advance (s t : List Stream) (budget : Nat) : Answer → Answer
  | .witness h => .witness h
  | .unknown i => match seek s t i budget with
    | none => .unknown (i+budget)
    | some j => .witness (.column j)

theorem seek_add (s t : List Stream) (i a b : Nat) :
    seek s t i (a+b) = (seek s t i a).or (seek s t (i+a) b) := by
  induction a generalizing i with
  | zero => simp [seek,Option.or]
  | succ a ih =>
    rw [Nat.succ_add,seek,seek]
    split
    · rfl
    · rw [ih,show i+1+a = i+(a+1) by omega]

theorem advance_add (s t : List Stream) (a b : Nat) (x : Answer) :
    advance s t b (advance s t a x) = advance s t (a+b) x := by
  cases x with
  | witness => rfl
  | unknown i =>
    simp only [advance,seek_add]
    cases seek s t i a <;> simp [Option.or,Nat.add_assoc]

def start (s t : List Stream) : Answer :=
  if s.length = t.length then .unknown 0 else .witness .length

def search (s t : List Stream) (n : Nat) := advance s t n (start s t)

def Clear (s t : List Stream) (n : Nat) :=
  s.length = t.length ∧ ∀ i < n, diff s t i = false

theorem unknown_iff {s t n j} :
    search s t n = .unknown j ↔ j = n ∧ Clear s t n := by
  simp only [search,start,Clear]
  split
  next eq =>
    simp only [advance,Nat.zero_add,eq,true_and]
    cases h : seek s t 0 n with
    | none =>
      have all := missed.mp h
      have good : ∀ i < n, diff s t i = false := fun i hi => all i (Nat.zero_le _) (by omega)
      exact ⟨fun h => ⟨(Answer.unknown.inj h).symm, good⟩,fun h => congrArg Answer.unknown h.1.symm⟩
    | some i =>
      have ⟨_,hi,bad,_⟩ := found h
      exact iff_of_false (by simp) fun e => by
        have := e.2 i (by omega)
        simp [bad] at this
  next ne => simp [advance,ne]

theorem search_sound {p q : Problem} {n h}
    (ok : search (word p) (word q) n = .witness h) : h.verify p q = true := by
  apply Hint.test
  unfold search start at ok
  split at ok
  · simp only [advance] at ok
    split at ok
    · contradiction
    next j e => cases ok; exact of_decide_eq_true (found e).2.2.1
  next ne =>
    cases ok
    intro eq
    exact ne (by simpa using congrArg List.length eq)

structure Session (p q : Problem) where
  left : List Stream
  right : List Stream
  budget : Nat
  answer : Answer
  source : left = word p ∧ right = word q
  correct : answer = search left right budget

def beginSearch (p q : Problem) : Session p q :=
  let l := word p
  let r := word q
  ⟨l,r,0,start l r,⟨rfl,rfl⟩,by unfold search; cases start l r <;> rfl⟩

variable {p q : Problem}

def Session.more (s : Session p q) (n : Nat) : Session p q :=
  ⟨s.left,s.right,s.budget+n,advance s.left s.right n s.answer,s.source,by
    rw [s.correct];exact advance_add _ _ _ _ _⟩

theorem Session.exact_answer (s : Session p q) :
    s.answer = search (word p) (word q) s.budget := by
  rw [s.correct,s.source.1,s.source.2]

theorem Session.eventual (s : Session p q) (i n : Nat)
    (bad : (word p).map (readBit i) ≠ (word q).map (readBit i))
    (enough : i < s.budget+n) :
    ∃ h, (s.more n).answer = .witness h ∧ h.verify p q = true := by
  rw [(s.more n).exact_answer]
  cases h : search (word p) (word q) (s.more n).budget with
  | witness c => exact ⟨c,rfl,search_sound h⟩
  | unknown j =>
    have := (unknown_iff.mp h).2.2 i enough
    simp [diff,bad] at this

end Cut
