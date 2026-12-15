import Delivery
import Plain

open Feedback

namespace Fresh
def run := emit DirectPair.body Twin.start
def Spec (n : Nat) (xs : List Twin.State) := xs = (List.range n).map Twin.halves
theorem proof (n : Nat) : Spec n (run n) :=
  emit_correct _ DirectPair.checked _ _ DirectPair.exact_values n
def entry := AuthorProject.Entry.mk run Spec proof PairIO.parse PairIO.display
end Fresh

namespace FasterGrowth
def run := emit DirectGrowth.body Growth.start
def Spec (n : Nat) (xs : List Growth.State) := xs = (List.range n).map Growth.value
theorem proof (n : Nat) : Spec n (run n) :=
  emit_correct _ DirectGrowth.checked _ _ DirectGrowth.exact_values n
def entry := AuthorProject.Entry.mk run Spec proof PairIO.parse PairIO.display
end FasterGrowth
