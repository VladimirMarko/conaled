import Controls

/-! One scalar per input suffices if the future only needs its sum. -/
namespace CounterZip
open PairCheck Progress Pulls

set_option autoImplicit false
set_option warningAsError true

abbrev Small := Cursor Nat Nat Nat

def project (s : Place) : Small := ⟨total s.left, total s.right, s.held⟩

def schedule (p q : Nat) : Producer Small State
  | ⟨i,j,none⟩ =>
    .inr ⟨i+1,j,if i % p == 0 then some i else none⟩
  | ⟨i,j,some x⟩ =>
    if j % q == 0 then .inl ((x,j),⟨i,j+1,none⟩)
    else .inr ⟨i,j+1,some x⟩

theorem clock (s : State) : total (counter s).2 = total s + 1 := by
  change s.2 + (s.1 + 1) = s.1 + s.2 + 1
  omega

theorem match_step (p q : Nat) (s : Place) :
    schedule p q (project s) =
      Sum.map (Prod.map id project) project (program p q s) := by
  rcases s with ⟨s,t,_|x⟩ <;>
    simp [program, pair, project, schedule, side, filterProducer,
      show ∀ s, (counter s).1 = total s from fun _ => rfl] <;>
    split <;> simp [project, clock] <;> rfl

theorem simulate (p q : Nat) (s : Place) (n : Nat) :
    run (schedule p q) (project s) n =
      Prod.map id project (run (program p q) s n) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [run, match_step]
    cases e : program p q s with
    | inr t => exact ih t
    | inl a =>
      rcases a with ⟨y,t⟩
      simp [ih]

def spent (s : Small) := s.left + s.right

theorem budget (p q : Nat) (s : Small) (k : Nat) :
    spent (run (schedule p q) s k).2 = spent s + k := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rcases s with ⟨i,j,_|x⟩
    · simp only [run, schedule, ih]
      unfold spent
      simp only
      omega
    · by_cases h : j % q = 0 <;> simp [run, schedule, h, ih] <;>
        unfold spent <;> simp only <;> omega

theorem spent_exact (p q : Nat) (s : Place) (k : Nat) :
    spent (project (run (program p q) s k).2) = spent (project s) + k := by
  have h := budget p q (project s) k
  rw [simulate] at h
  exact h

theorem replay (p q : Nat) (s : Place) (ns : List Nat) :
    ns.foldl (resume (schedule p q)) ([], project s) =
      Prod.map id project (ns.foldl (resume (program p q)) ([], s)) := by
  rw [history, history, simulate]

end CounterZip
