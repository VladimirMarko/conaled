import Search
import Compare

/-! Check a fixed observation without deciding equality of Boolean streams. -/

namespace Cut
open FactorModel FreeMagma Identities

abbrev Stream := Nat → Bool

def allZero (eq : DecidableEq Stream) (s : Stream) : Decidable (∀ i, s i = false) :=
  let _ := eq s (fun _ => false)
  decidable_of_iff (s = fun _ => false) ⟨fun h i => congrFun h i, fun h => funext h⟩

def eqStreams (test : ∀ s : Stream, Decidable (∀ i, s i = false)) : DecidableEq Stream :=
  fun s t =>
    let d : Stream := fun i => decide (s i ≠ t i)
    let _ := test d
    decidable_of_iff (∀ i, d i = false) (by
      constructor
      · intro h
        funext i
        simpa [d] using h i
      · intro h i
        simp [d, h])

def pulse (i : Nat) : Stream := fun j => decide (i = j)
def first : FreeMagma Stream := of (pulse 0) * of (pulse 17)
def second : FreeMagma Stream := of (pulse 0) * of (pulse 19)

def runCase (p q : FreeMagma Stream) (c : Clue Stream) :=
  (produce p q c).map fun e => (e.seed, (states (window e.seed)).length, e.check p q)

def differing : Clue Stream := .position 1 (fun s => s 17)
#eval runCase first second differing
#eval runCase first second (.position 1 (fun s => s 42))
#eval runCase first second (.position 2 (fun s => s 17))
#eval runCase first second .length
#eval runCase first (of (pulse 0)) .length
#eval (Exhibit.mk (fun s : Stream => s 17) []).check first second

theorem supplied : produce first second differing = some ⟨fun s => s 17, [false, true]⟩ := by
  rfl

theorem authored_failure : ¬ AuthorText.user_FiniteLaw Stream first second := by
  intro h
  have ne := of_decide_eq_true (produce_sound supplied)
  exact ne ((same_finite _ _).mp h _ (states _) (cover _) (input _ ∘ fun s => s 17))

#print axioms authored_failure
#print axioms eqStreams
end Cut
