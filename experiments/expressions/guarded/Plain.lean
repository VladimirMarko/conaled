import Feedback
import Baseline
import Changed

namespace DirectPair
open Feedback SquareKit.GuardedStreams SquareKit.GuardedStreamCompiler

def cross (s : Nat × Nat) := (s.2, s.1 + 1)
def body : Code (Nat × Nat) := .delay Twin.start (.app cross .recur)
theorem checked : guarded body = true := rfl
def values := result body checked Twin.start
theorem exact_values : values = Twin.halves :=
  agrees body checked Twin.start Twin.halves (from_step _ cross _ rfl Twin.square)

def total (s : Nat × Nat) := s.1 + s.2
def totals := lift total values
def count : Code Nat := .delay 0 (.zip Nat.add (.ref totals) .recur)
theorem safe : guarded count = true := rfl
def sums := result count safe 0
theorem sum_law : sums = fun n => ((List.range n).map totals).sum := accumulated totals 0

end DirectPair
namespace DirectGrowth
open Feedback SquareKit.GuardedStreams SquareKit.GuardedStreamCompiler

def cross (s : Nat × Nat) := (s.2 + 1, 2 * s.1 + 1)
def body : Code (Nat × Nat) := .delay Growth.start (.app cross .recur)
theorem checked : guarded body = true := rfl
def values := result body checked Growth.start
theorem exact_values : values = Growth.value :=
  agrees body checked Growth.start Growth.value (from_step _ cross _ rfl Growth.square)

def total (s : Nat × Nat) := s.1 + s.2
def totals := lift total values
def count : Code Nat := .delay 0 (.zip Nat.add (.ref totals) .recur)
theorem safe : guarded count = true := rfl
def sums := result count safe 0
theorem sum_law : sums = fun n => ((List.range n).map totals).sum := accumulated totals 0

end DirectGrowth
