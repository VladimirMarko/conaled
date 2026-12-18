import SquareKit.PartialLoop
import SquareKit.GuardedStreams

/-! A seed and an autonomous update determine both a guarded stream and
a counter program for observing a coordinate. -/
namespace SquareKit.GuardedStreams
open PartialLoop
variable {A B : Type}

structure Clock (A : Type) where
  seed : A
  next : A → A

def Clock.eqn (p : Clock A) (s : Stream A) := cons p.seed (p.next ∘ s)

theorem Clock.guarded (p : Clock A) : Guarded p.eqn := by
  intro n s t h
  cases n with
  | zero => rfl
  | succ i => exact congrArg p.next (h i (Nat.lt_succ_self _))

namespace Clock

/-- A finite observation of a seeded clock. -/
def advance (f : A → A) : Body (Nat × A) A (Nat × A) :=
  .branch (fun (n,x) => match n with
    | 0 => Sum.inl x
    | k+1 => Sum.inr (k,x))
    (.done id) (.jump fun (k,x) => (k,f x))

theorem advance_correct (f : A → A) (a : A) (n : Nat) :
    run (advance f) (n+1) (.inr (n,a)) = .inl (f^[n] a) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [tick, Function.iterate_succ_apply]
    exact ih (f a)

theorem at_tick (p : Clock A) (n : Nat) :
    run (advance p.next) (n+1) (.inr (n,p.seed)) =
      .inl (solve p.eqn p.seed n) := by
  rw [advance_correct]
  congr 1
  induction n with
  | zero => exact (congrFun (solve_fixed p.guarded p.seed) 0).symm
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    exact (congrFun (solve_fixed p.guarded p.seed) (i+1)).symm

/-- Seed and update preservation suffice on every coordinate. -/
theorem map (p : Clock A) (q : Clock B) (f : A → B)
    (seed : f p.seed = q.seed) (step : ∀ x, f (p.next x) = q.next (f x)) :
    f ∘ solve p.eqn p.seed = solve q.eqn q.seed := by
  apply map_solution p.guarded q.guarded
  intro s
  funext n
  cases n with
  | zero => exact seed
  | succ i => exact step (s i)

end Clock
end SquareKit.GuardedStreams
