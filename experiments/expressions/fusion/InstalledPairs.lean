import Examples.SequencePrograms
import Applications.Progress.SequenceTotal
import Schedule

set_option autoImplicit false
set_option warningAsError true

namespace CounterZip

open Progress Progress.Sequence Projects.P_Twin SquareKit.PartialSpine

def source : Source Nat := ⟨State,user_start,embed (guarded counter)⟩

def move (s : Place) : Progress.Sequence.Cursor State State Nat := ⟨s.left,s.right,s.held⟩

def authored (p q : Nat) : Source State :=
  (selects p q).fold Progress.Sequence.machine (usePorts source source)

theorem started (p q : Nat) : Simulates (embed (program p q))
    (authored p q).step move := by
  change Simulates _ (pair
    (through (fun a => if a % p == 0 then some a else none) (embed (guarded counter)))
    (through (fun a => if a % q == 0 then some a else none) (embed (guarded counter)))) move
  rintro ⟨s,t,_|a⟩ <;>
    simp [move, pair, embed, through, guarded, program, Pulls.pair, side, filterProducer]
  · by_cases h : (counter s).1 % p = 0 <;> simp [h,move]
  · by_cases h : (counter t).1 % q = 0 <;> simp [h,move]

theorem projected (p q : Nat) :
    Simulates (embed (program p q)) (embed (schedule p q)) project := by
  intro s
  simp only [embed, match_step]
  cases program p q s <;> rfl

theorem installed_square (p q : Nat) :
    meaning (embed (schedule p q)) (project start) =
      Observations.zipLeft (Observations.filter (fun x => some (x % p == 0)) (decode source))
        (Observations.filter (fun y => some (y % q == 0)) (decode source)) :=
  ((projected p q).meaning_eq start).trans
    (((started p q).meaning_eq start).symm.trans (pairs source source p q))

def checkpoint (p q : Nat) : Nat → Place
  | 0 => start
  | i+1 => afterPair p q i

theorem next_checkpoint (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    ∀ i, ∃ k, Evaluates (embed (program p q)) (checkpoint p q i)
      (some (answer p q i, checkpoint p q (i+1))) k := by
  rintro (_|i)
  · refine ⟨2, embed_evaluates ?_⟩
    have h := Pulls.pair_next (hit p 0) (hit q 0)
    simp only [Nat.mul_zero] at h
    simp only [checkpoint, start, answer, afterPair, Nat.mul_zero]
    exact h
  · exact ⟨p+q, embed_evaluates (interval p q i hp hq)⟩

theorem unbounded (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    meaning (embed (schedule p q)) (project start) =
      stream (Stream'.corec' (fun i => (answer p q i,i+1)) 0) := by
  rw [(projected p q).meaning_eq]
  exact total _ (fun i => (answer p q i,i+1)) (checkpoint p q)
    (next_checkpoint p q hp hq) 0

/-- Forget the index and work with the reachable pair boundaries alone. -/
theorem boundary_stream (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    ∃ c : Coalgebra (Set.range (checkpoint p q)) State,
      ∀ t, SpineObservations.observations (program p q) t.val =
        stream (Stream'.corec' c t) := by
  have closed : ∀ s, s ∈ Set.range (checkpoint p q) → ∃ a t k,
      Evaluates (embed (program p q)) s (some (a,t)) k ∧ t ∈ Set.range (checkpoint p q) := by
    rintro _ ⟨i,rfl⟩
    obtain ⟨k,h⟩ := next_checkpoint p q hp hq i
    exact ⟨_,_,k,h,_,rfl⟩
  obtain ⟨c,h,_⟩ := unfolds _ _ closed
  exact ⟨c,fun t => (embed_square _ _).symm.trans (h t)⟩

theorem same_budget (p q n : Nat) (s : Place) :
    observe (embed (schedule p q)) n (project s) = observe (embed (program p q)) n s :=
  (projected p q).observe_eq n s

/-- A second zip may treat the proved productive schedule as a total input. -/
theorem pair_again (p q : Nat) (hp : 0 < p) (hq : 0 < q) (right : Source Nat) :
    meaning (pair (embed (schedule p q)) right.step) ⟨project start,right.seed,none⟩ =
      Observations.zipStream (Stream'.corec' (fun i => (answer p q i,i+1)) 0)
        (decode right) := by
  rw [pair_square, unbounded p q hp hq, Observations.zipLeft_stream]
  rfl

/-- Modulo zero leaves its argument unchanged. Once the right clock has
advanced, a held value waits forever. -/
theorem starved (p i j x n : Nat) :
    observe (embed (schedule p 0)) n ⟨i,j+1,some x⟩ = .bottom := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [observe]
    simpa [embed, schedule] using ih (j+1)

theorem one_only (n : Nat) :
    observe (embed (schedule 1 0)) (n+3) (project start) =
      .cons (0,0) .bottom := by
  exact congrArg (SquareKit.PartialSpine.cons (0,0)) (starved 1 2 0 1 n)

theorem same_future :
    meaning (embed (program 2 3)) rewind = meaning (embed (program 2 3)) paused :=
  silence rfl

end CounterZip
