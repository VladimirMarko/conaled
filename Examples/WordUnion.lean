import Applications.Parallel.PrefixUnion
import Examples.WordRoutes

/-! Combine the two initial buckets. Leave all data-dependent
discoveries to the old dynamic scheduler. -/
namespace StackMachine.Wiring.Incremental.Chain
open Applications.Parallel.PrefixDAG Sparse Slots Rebinding Search Frontier

namespace Joined
variable {M : Type} [Monoid M] [DecidableEq M] (μ : Bool → M)

def update (s : Device M Reverse.Index) (x y : List Bool) :=
  let l := measureOf μ x
  let b := measureOf μ y
  let z := together s.index (changed s.left l) (changed s.right b)
  let u := Reader.run s.src.read (seeds l b) (Reverse.users s.index) (s.src.middle+2) s.table z.queue
  ({s with left := l,right := b,x,y,table := u.1},u.2,z)

theorem update_eq (s : Device M Reverse.Index) (x y : List Bool) :
    let a := update μ s x y
    let b := refresh rankedRoute μ s x y
    a.1 = b.1 ∧ a.2.1 = b.2.1 := by
  simp only [update,refresh,together_eq,rankedRoute,and_self]

theorem projected {s : Device M Reverse.Index} {t : Compact M}
    (h : Related rankedRoute s t) (x y : List Bool) :
    let a := update μ s x y
    let b := rebind μ t x y
    Related rankedRoute a.1 b.1 ∧ Reader.visits a.2.1 = Reader.visits b.2.1 := by
  obtain ⟨v,w⟩ := update_eq μ s x y
  simp only [v,w]
  exact h.refresh μ x y

def command (s : Device M Reverse.Index) : Action → Device M Reverse.Index
  | .input x y => (update μ s x y).1
  | .patch d p => dispatch rankedRoute μ s (.patch d p)

theorem command_eq : command μ = dispatch rankedRoute μ := by
  funext s e
  cases e with
  | input x y => exact (update_eq μ s x y).1
  | patch => rfl

open SquareKit.Author

theorem observed (d : Source) (x y : List Bool) (es : List Action) (i : Nat) :
    let u := es.foldl follow (d,x,y)
    let z := (es.foldl (command μ) (install rankedRoute μ d x y)).view (PositiveTrie.empty [])
    (z.get i).1 = (binaryValue (List Bool) List.append u.1.code u.2.1 u.2.2)[i]? ∧
      z.get i = ((bind u.1.code u.2.1 u.2.2).fresh μ).get i := by
  rw [command_eq]
  exact (after_edits ranked_sound μ d x y es i).2

end Joined
end StackMachine.Wiring.Incremental.Chain
