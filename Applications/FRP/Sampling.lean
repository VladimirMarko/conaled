import Applications.FRP.TemporalCausality
import SquareKit.GuardedStreams

/-! Coordinate, prefix and processor observations on a one-sided discrete clock.
Sampling below always starts at zero. -/
namespace Temporal
open Progress
namespace Sampling
universe u
variable {A B C : Type u}

theorem prefix_iff (x y : Stream A) (n : Nat) :
    prefixOf x n = prefixOf y n ↔ ∀ i, i < n → x i = y i := by
  induction n generalizing x y with
  | zero => simp [prefixOf]
  | succ n ih =>
    rw [prefixOf, prefixOf, List.cons.injEq, ih]
    constructor
    · rintro ⟨head, tail⟩ (_ | i) hi
      · exact head
      · exact tail i (by omega)
    · intro h
      exact ⟨h 0 (by omega), fun i hi => h (i+1) (by omega)⟩

/-- A semantic upper bound. The algorithm may ask for more input. -/
def Ahead (k : Nat) (f : Stream A → Stream B) : Prop :=
  ∀ n x y, (∀ i, i ≤ n + k → x i = y i) → f x n = f y n

theorem synchronous_iff (f : Stream A → Stream B) :
    Synchronous f ↔ SquareKit.GuardedStreams.Causal f := by
  constructor
  · intro h n x y e
    exact (prefix_iff _ _ _).mp (h x y (n+1)
      ((prefix_iff _ _ _).mpr fun i hi => e i (by omega))) n (by omega)
  · intro h x y n e
    exact (prefix_iff _ _ _).mpr fun i hi =>
      h i x y fun j hj => (prefix_iff _ _ _).mp e j (by omega)

theorem of_delivery {p : Processor A B} {w : Nat → Nat} {k : Nat}
    (h : DeliversWithin p w) (bound : ∀ n, p.demand (n+1) ≤ n+1+k) :
    Ahead k p.meaning := by
  intro n x y e
  have eq := delivery_causal h x y (n+1) ((prefix_iff _ _ _).mpr fun i hi =>
    e i (by have := bound n; omega))
  exact (prefix_iff _ _ _).mp eq n (by omega)

theorem Ahead.comp {f : Stream A → Stream B} {g : Stream B → Stream C}
    {k l : Nat} (hg : Ahead l g) (hf : Ahead k f) : Ahead (l+k) (g ∘ f) := by
  intro n x y h
  exact hg n _ _ fun i hi => hf i _ _ fun j hj => h j (by omega)

/-- Observe just ticks 0,2,4,... . -/
def even (x : Stream A) : Stream A := fun n => x (2*n)

def clock (A : Type u) : Squares.Rep where
  R := Stream A
  S := Stream A
  decode := even

private def hold (x : Stream A) : Stream A := fun n => x (n/2)

private theorem read (s : Squares.Square (clock A) (clock B)) (x : Stream A) (n : Nat) :
    s.impl (hold x) (2*n) = s.spec x n := by
  have h : even (hold x) = x := by funext i; simp [even, hold]
  exact congrFun ((s.commutes (hold x)).trans (congrArg s.spec h)) n

/-- Complete each input with repeated samples. Commutation ensures the discarded
coordinates cannot affect the observed result. -/
theorem downsample (s : Squares.Square (clock A) (clock B)) {k : Nat}
    (h : Ahead k s.impl) : Ahead (k/2) s.spec := by
  intro n x y e
  rw [← read s x n, ← read s y n]
  exact h _ _ _ fun i hi => e (i/2) (by omega)

theorem strict (s : Squares.Square (clock A) (clock B))
    (h : SquareKit.GuardedStreams.Guarded s.impl) :
    SquareKit.GuardedStreams.Guarded s.spec := by
  intro n x y e
  rw [← read s x n, ← read s y n]
  exact h _ _ _ fun i hi => e (i/2) (by omega)

/-- Given fillers a and b (possibly equal), the strict bound justifies solving
at both clocks and uniqueness identifies their slow observations. -/
theorem feedback (s : Squares.Square (clock A) (clock A))
    (h : SquareKit.GuardedStreams.Guarded s.impl) (a b : A) :
    even (SquareKit.GuardedStreams.solve s.impl a) = SquareKit.GuardedStreams.solve s.spec b := by
  apply SquareKit.GuardedStreams.unique (strict s h)
  exact (congrArg even (SquareKit.GuardedStreams.solve_fixed h a)).trans (s.commutes _)

end Sampling
end Temporal
