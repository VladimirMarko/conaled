import Forms

namespace B
open Forms PartialLoop SelectedFixedPoint

abbrev Registers := Nat × Nat
abbrev Audited := Registers × Nat

def flat (rate : Nat) (_ : Nat) := rate
def rising (rate remaining : Nat) := rate + remaining

def meter (permit : Bool) (inc : Nat → Nat) : Loop Registers Nat where
  stop s := permit && (s.1 == 0)
  give := Prod.snd
  recur s := if permit then (s.1 - 1, s.2 + inc s.1) else s

def audit (permit : Bool) (inc : Nat → Nat) : Loop Audited Nat where
  stop x := (meter permit inc).stop x.1
  give x := (meter permit inc).give x.1
  recur x := ((meter permit inc).recur x.1, x.2 + 1)

theorem delivery (permit : Bool) (inc : Nat → Nat) (s : Registers) (a : Nat) :
    (∃ n, run (meter permit inc).body n (.inr s) = .inl a) ↔
      a ∈ solution (operator (denote (meter permit inc).body)) s :=
  (adequate _ _ _).symm

def surcharge (inc : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => inc (n+1) + surcharge inc n

theorem enabled (inc : Nat → Nat) (remaining charge : Nat) :
    run (meter true inc).body (remaining+1) (.inr (remaining,charge)) =
      .inl (charge + surcharge inc remaining) := by
  induction remaining generalizing charge with
  | zero => rfl
  | succ n ih =>
    rw [tick, surcharge, ← Nat.add_assoc]
    exact ih (charge + inc (n+1))

theorem disabled (inc : Nat → Nat) (s : Registers) (budget : Nat) :
    run (meter false inc).body budget (.inr s) = .inr s := by
  induction budget with
  | zero => rfl
  | succ n ih => rw [tick]; exact ih

theorem erase_audit (permit : Bool) (inc : Nat → Nat) (ns : List Nat) (x : Audited) :
    ns.foldl (fun z n => run (meter permit inc).body n z) (.inr x.1) =
      Sum.map id Prod.fst (run (audit permit inc).body ns.sum (.inr x)) :=
  Loop.move (audit permit inc) (meter permit inc) Prod.fst
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) ns x

example : run (meter true (flat 3)).body 3 (.inr (2,5)) = .inl 11 :=
  enabled (flat 3) 2 5

example : run (meter true (rising 3)).body 3 (.inr (2,5)) = .inl 14 :=
  enabled (rising 3) 2 5

theorem changed_answer :
    run (meter true (flat 3)).body 3 (.inr (2,5)) ≠
      run (meter true (rising 3)).body 3 (.inr (2,5)) := by
  rw [enabled, enabled]
  decide

example : 11 ∈ solution (operator (denote (meter true (flat 3)).body)) (2,5) :=
  (delivery true (flat 3) (2,5) 11).mp ⟨3, enabled (flat 3) 2 5⟩

example : 14 ∈ solution (operator (denote (meter true (rising 3)).body)) (2,5) :=
  (delivery true (rising 3) (2,5) 14).mp ⟨3, enabled (rising 3) 2 5⟩

example : run (meter false (flat 3)).body 4 (.inr (2,5)) = .inr (2,5) :=
  disabled (flat 3) (2,5) 4

example : run (meter false (rising 3)).body 4 (.inr (2,5)) = .inr (2,5) :=
  disabled (rising 3) (2,5) 4

example : run (audit false (rising 3)).body 4 (.inr ((0,5),1)) = .inr ((0,5),5) := rfl

example : [1,1].foldl (fun z n => run (meter true (flat 3)).body n z) (.inr (2,5)) =
    .inr (0,11) :=
  erase_audit true (flat 3) [1,1] ((2,5),1)

example : [1,1].foldl (fun z n => run (meter true (rising 3)).body n z) (.inr (2,5)) =
    .inr (0,14) :=
  erase_audit true (rising 3) [1,1] ((2,5),1)

end B
