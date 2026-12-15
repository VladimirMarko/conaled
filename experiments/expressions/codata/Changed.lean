import StreamEquations
import PairIO

namespace Growth
abbrev State := Nat × Nat
def start : State := (0, 0)
def observe (s : State) := s
def next (s : State) : State := (s.2 + 1, 2 * s.1 + 1)
def step (s : State) := (observe s, next s)
def scale (i : Nat) := 2 ^ (i / 2) - 1
def value (i : Nat) : State :=
  (scale i + scale (i+1), scale (i+1) + 2 * scale i)

theorem grow (i : Nat) : scale (i+2) = 2 * scale i + 1 := by
  unfold scale
  rw [Nat.add_div_right i (by decide), Nat.pow_succ]
  have h : 0 < 2 ^ (i / 2) := Nat.pow_pos (by decide)
  omega

theorem square (i : Nat) : step (value i) = (value i, value (i + 1)) := by
  unfold step observe next value
  rw [grow]
  refine Prod.ext rfl ?_
  refine Prod.ext rfl ?_
  simp only
  omega

def run (n : Nat) := Progress.unfold step start n
def Spec (n : Nat) (xs : List State) := xs = (List.range n).map value

theorem sound (n : Nat) : Spec n (run n) :=
  Progress.prefix_by_time step value value square n

def entry := AuthorProject.Entry.mk run Spec sound PairIO.parse PairIO.display
end Growth
