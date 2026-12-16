import Resume

namespace Cut

def calls (s t : List Stream) : Nat → Nat → Nat
  | _, 0 => 0
  | i, n+1 => if diff s t i then 1 else calls s t (i+1) n + 1

theorem calls_eq (s t : List Stream) (i n : Nat) :
    calls s t i n = match seek s t i n with
    | none => n
    | some j => j+1-i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [calls, seek]
    split
    · simp only; omega
    · rw [ih]
      cases e : seek s t (i+1) n with
      | none => rfl
      | some j =>
        have := (found e).1
        simp only
        omega

def spent (start n : Nat) : Answer → Nat
  | .unknown _ => n
  | .witness .length => 0
  | .witness (.column i) => (i+1)-start

def Session.cost {p q : Problem} (s : Session p q) (n : Nat) :=
  match s.answer with
  | .witness _ => 0
  | .unknown i => calls s.left s.right i n

theorem Session.spent_eq {p q : Problem} (s : Session p q) (n : Nat) :
    spent s.budget n (s.more n).answer = s.cost n := by
  have a := s.correct
  simp only [cost,more]
  cases h : s.answer with
  | unknown i =>
    have hi := (unknown_iff.mp (a.symm.trans h)).1
    subst i
    simp only [advance,calls_eq]
    cases seek s.left s.right s.budget n <;> rfl
  | witness witness =>
    cases witness with
    | length => rfl
    | column j =>
      have bound : j < s.budget := by
        have e := a.symm.trans h
        unfold search start at e
        split at e
        · simp only [advance] at e
          split at e
          · contradiction
          next i eq =>
            cases e
            simpa using (found eq).2.1
        · cases e
      simp [advance,spent,Nat.sub_eq_zero_of_le bound]

end Cut
