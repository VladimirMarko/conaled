import Clients

namespace PolicySearch

variable {I X Y : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y]

def trial (a : Monitor I X) (b : Monitor I Y) (n : Nat) : Nat × Nat × Nat × Nat × Nat :=
  (n,Fintype.card (Table I n),(solutions a b n).card,
    Fintype.card (Skeleton I n),(working a b n).card)

#eval [0,1,2,3].map (trial Gaps.grammar Gaps.tag)
#eval [0,1,2].map (trial zeros pulse)

private theorem pulse_search :
    (working zeros pulse 3).Nonempty := by
  rw [working_iff,feasible_iff]
  exact ⟨pulse,fun _ _ => rfl⟩

private theorem cycle_reachable (i : Fin 3) :
    ∃ w : List Unit, w.foldl Gaps.cycle.next Gaps.cycle.start = i :=
  no_waste Gaps.cycle Gaps.grammar Gaps.tag Gaps.valid (by simp [Gaps.cycle_size]) i

end PolicySearch
