import StreamEquations
import PairIO

namespace Twin
abbrev State := Nat × Nat
def start : State := (0, 0)
def observe (s : State) := s
def next (s : State) : State := (s.2, s.1 + 1)
def step (s : State) := (observe s, next s)
def halves (i : Nat) : State := (i / 2, (i + 1) / 2)

theorem square (i : Nat) : step (halves i) = (halves i, halves (i + 1)) :=
  Prod.ext rfl (Prod.ext rfl (Nat.add_div_right i (Nat.succ_pos 1)).symm)

def run (n : Nat) := Progress.unfold step start n
def Spec (n : Nat) (xs : List State) := xs = (List.range n).map halves

theorem sound (n : Nat) : Spec n (run n) :=
  Progress.prefix_by_time step halves halves square n

def entry := AuthorProject.Entry.mk run Spec sound PairIO.parse PairIO.display
end Twin
