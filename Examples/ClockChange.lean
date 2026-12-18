import Applications.FRP.Sampling
import Applications.FRP.Idle
import Examples.FRPTrace

/-! Positive and negative tests for clock changes on streams and packet schedules. -/
namespace Examples.ClockChange
open Progress Temporal Temporal.Sampling
open SquareKit.GuardedStreams (Guarded cons)

private theorem anticipates :
    Function.Commute (shift (A := Nat)) shift ∧ ¬ Synchronous (shift (A := Nat)) :=
  ⟨fun _ => rfl, shift_not_synchronous⟩

private def stamp (x : Stream Nat) : Stream Nat := fun n => x n + n

private theorem stamped :
    Synchronous stamp ∧ ¬ Function.Commute stamp shift ∧ ¬ Guarded stamp := by
  refine ⟨(synchronous_iff _).mpr (fun n _ _ h => congrArg (· + n) (h n le_rfl)), ?_, ?_⟩
  · intro h
    have e := congrFun (h (fun _ => 0)) 0
    contradiction
  · intro h
    have e := h 0 (fun _ => 0) (fun _ => 1) (by simp)
    contradiction

/-- Even a one-step lookahead bound does not supply a sampling square. -/
private theorem loses_odd : ¬ ∃ g : Stream Nat → Stream Nat,
    ∀ x, even (shift x) = g (even x) := by
  rintro ⟨g, h⟩
  have same : even (fun _ => 0) = even (fun i => i % 2) := by
    funext i
    simp [even]
  have e := congrFun (((h _).trans (congrArg g same)).trans (h _).symm) 0
  contradiction

private def advanceTwo : Squares.Square (clock Nat) (clock Nat) where
  impl := (dropProcessor 2).meaning
  spec := shift
  commutes x := by
    funext n
    change x (2*n+2) = x (2*(n+1))
    rw [Nat.mul_add, Nat.mul_one]

private def label : Squares.Square (clock Nat) (clock Nat) where
  impl := stamp
  spec x n := x n + 2*n
  commutes _ := rfl

private def pipeline := Squares.compose label advanceTwo

/-- The shift is charged on the input side of the time-dependent consumer.
At slow tick zero even one fewer tick of lookahead would be unsound. -/
private theorem cascade :
    (∀ x, even (pipeline.impl x) = pipeline.spec (even x)) ∧
    Ahead 2 pipeline.impl ∧ Ahead 1 pipeline.spec ∧ ¬ Synchronous pipeline.spec := by
  have h : Ahead 2 pipeline.impl :=
    Ahead.comp (k := 2) (l := 0) (f := advanceTwo.impl) (g := stamp)
      ((synchronous_iff _).mp stamped.1)
      (of_delivery (drop_delivery 2) (fun _ => le_rfl))
  refine ⟨pipeline.commutes, h, downsample pipeline (k := 2) h, ?_⟩
  intro e
  have bad := e (fun _ => 0) id 1 rfl
  contradiction

/-- A discarded tick can read tomorrow even when all retained ticks are causal. -/
private def hidden : Squares.Square (clock Nat) (clock Nat) where
  impl x n := if n % 2 = 0 then x n else x (n+1)
  spec := id
  commutes x := by
    funext n
    change (if 2*n % 2 = 0 then x (2*n) else x (2*n+1)) = x (2*n)
    simp

private theorem not_reflected : Synchronous hidden.spec ∧ ¬ Synchronous hidden.impl := by
  refine ⟨fun _ _ _ e => e, ?_⟩
  intro h
  have bad := h (fun _ => 0) (fun i => i / 2) 2 rfl
  contradiction

private def delayed : Squares.Square (clock Nat) (clock Nat) where
  impl := cons 4 ∘ cons 9
  spec := cons 4
  commutes x := by
    funext n
    cases n with
    | zero => rfl
    | succ n =>
      change cons 4 (cons 9 x) (2*(n+1)) = x (2*n)
      rw [Nat.mul_add, Nat.mul_one]
      rfl

open SquareKit.GuardedStreams (solve cons_guarded causal_comp_guarded)

private theorem empty_alphabet :
    Guarded (id : Stream Empty → Stream Empty) ∧ ¬ Nonempty (Stream Empty) :=
  ⟨fun _ x => (x 0).elim, fun ⟨x⟩ => (x 0).elim⟩

private theorem loop (a b : Nat) : even (solve delayed.impl a) = solve delayed.spec b :=
  feedback delayed (causal_comp_guarded (F := cons 4) (G := cons 9) (fun n x y h =>
    cons_guarded 4 n x y fun i hi => h i hi.le) (cons_guarded 9)) a b

/-- One tick of anticipation cancels the only guard. Both constant streams solve
the resulting equation, despite synchronous dependence. -/
private theorem cancellation :
    shift ∘ cons 4 = (id : Stream Nat → Stream Nat) ∧
    ∃ x y : Stream Nat, x ≠ y ∧ x = shift (cons 4 x) ∧ y = shift (cons 4 y) :=
  ⟨rfl, fun _ => 0, fun _ => 1, fun e => Nat.zero_ne_one (congrFun e 0), rfl, rfl⟩

section
open FRPSpec.Frontier.Trace Examples.FRPTrace

private theorem late (k m : Nat) :
    (delivered.idleStart k).Fair ∧
    observe (run start packets (idle k rightFirst) m) 2 =
      (if 2+k ≤ m then some [3,4,3] else none) :=
  ⟨delivered_fair.idleStart k, first_idle (n := 1) (by decide) (by decide) k m⟩

private theorem misses_any_deadline (m : Nat) :
    ∃ a : Schedule, ∃ d : Delivery a, d.Fair ∧
      observe (run start packets a m) 2 = none ∧
      ∀ j, m+2 ≤ j → observe (run start packets a j) 2 = some [3,4,3] := by
  refine ⟨idle m rightFirst, delivered.idleStart m, (late m m).1, ?_, ?_⟩
  · rw [(late m m).2, ite_eq_right (by omega)]
  · intro j hj
    rw [(late m j).2, ite_eq_left (by omega)]

end
end Examples.ClockChange
