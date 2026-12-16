import Applications.Parallel.PrefixSplit
import Examples.WordUnion

/-! Preserve old versions and the joint start, delaying only later notifications. -/

namespace StackMachine.Wiring.Incremental.Chain.Joined
open Applications.Parallel.PrefixDAG Sparse Slots Rebinding Search Frontier
variable {M : Type} [Monoid M] [DecidableEq M] (μ : Bool → M)

def feedSplit (s : Device M Reverse.Index) (x y : List Bool) :=
  let l := measureOf μ x
  let b := measureOf μ y
  let z := together s.index (changed s.left l) (changed s.right b)
  let u := Split.run s.src.read (seeds l b) (Reverse.users s.index)
    (s.src.middle+2) s.table (Split.beginWith z.queue)
  ({s with left := l,right := b,x,y,table := u.1},u.2)

theorem feedSplit_eq (s : Device M Reverse.Index) (x y : List Bool) :
    let a := update μ s x y
    feedSplit μ s x y = (a.1,Reader.visits a.2.1) := by
  have h (i j : Bool) : Sorted (together s.index i j).queue := by
    rw [together_eq]
    exact Reader.sorted _ _ _
  simp only [feedSplit,update,Split.transfer _ _ _ _ _ (h _ _)]

def applySplit (s : Device M Reverse.Index) : Action → Device M Reverse.Index
  | .input x y => (feedSplit μ s x y).1
  | .patch d p => dispatch rankedRoute μ s (.patch d p)

theorem applySplit_eq : applySplit μ = command μ := by
  funext s e
  cases e with
  | input x y => simp only [applySplit,command,feedSplit_eq]
  | patch => rfl

end StackMachine.Wiring.Incremental.Chain.Joined
