import Gaps

namespace CounterZip
open Projects.P_Twin Progress Pulls

set_option autoImplicit false
set_option warningAsError true

def paused : Place := ⟨user_halves 3, user_halves 3, some 2⟩

theorem six : run (program 2 3) start 6 = ([(0,0)], paused) := rfl

theorem seven : run (program 2 3) paused 1 = ([(2,3)], afterPair 2 3 1) := rfl

theorem next_four : run (program 2 4) paused 1 =
    ([], ⟨user_halves 3, user_halves 4, some 2⟩) := rfl

theorem dropped : run (program 2 3) {paused with held := none} 3 =
    ([(4,3)], ⟨user_halves 5, user_halves 4, none⟩) := rfl

def rewind : Place := ⟨user_halves 2, user_halves 3, none⟩

theorem reread : run (program 2 3) rewind 2 = run (program 2 3) paused 1 := rfl

theorem delayed : search (program 2 3) 1 rewind = none := rfl

theorem direct : search (program 2 3) 1 paused =
    some (((2,3), afterPair 2 3 1), 1) := rfl

theorem pending : ¬ Delivers (program 2 3) start [(0,0)] paused 6 := by
  intro h
  have first := delivers 2 3 0 (by decide) (by decide)
  have same := Delivers.unique h first
  omega

def blocked := pair (side 2) (filterProducer (fun _ => false) counter)

theorem forever (n : Nat) (t : State) :
    search blocked n ⟨user_halves 3,t,some 2⟩ = none := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    simp [search, blocked, pair, filterProducer]
    exact ih _

theorem silent : ¬ Terminates blocked paused := by
  rintro ⟨a,k,h⟩
  have e := search_complete h (Nat.le_refl k)
  have absent : search blocked k paused = none := forever k (user_halves 3)
  rw [absent] at e
  contradiction

/-- A finite right input reports end on the next attempted read past its last item. -/
def limited (limit : Nat) : Machine Place (Option (State × Place)) :=
  fun s =>
    if s.held.isSome ∧ PairCheck.total s.right ≥ limit then .inl none
    else Sum.map some id (program 2 3 s)

theorem end_seen : search (limited 3) 1 paused = some (none, 1) := rfl
theorem end_unknown : search (limited 3) 0 paused = none := rfl
theorem longer : search (limited 4) 1 paused =
    some (some ((2,3), afterPair 2 3 1), 1) := rfl

end CounterZip
