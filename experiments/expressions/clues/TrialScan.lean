import Logic
import Charge
import Bound

namespace Cut
open FreeMagma Identities

def quiet : Stream := fun _ => false

def compareBudgets (p q : Problem) (budgets : List Nat) : IO Unit := do
  let mut s := beginSearch p q
  let mut warm := 0
  let mut fresh := 0
  for n in budgets do
    let t := s.more n
    let independent := (beginSearch p q).more t.budget
    unless t.answer = independent.answer do throw (IO.userError "resumption")
    warm := warm + spent s.budget n t.answer
    fresh := fresh + spent 0 t.budget independent.answer
    s := t
  let mut checked := false
  if let .witness h := s.answer then
    unless h.verify p q do throw (IO.userError "finite model")
    checked := true
  IO.println s!"{s.left.length} {s.right.length} {s.budget} {warm} {fresh} {repr s.answer} {checked}"

private theorem unequal : (beginSearch first (of quiet)).answer = .witness .length := rfl

private theorem before : ((beginSearch first second).more 17).answer = .unknown 17 := by
  decide +kernel

private theorem difference :
    (((beginSearch first second).more 17).more 1).answer = .witness (.column 17) := by
  decide +kernel

private theorem wrong : (Hint.column 16).verify first second = false := by decide +kernel

private theorem supplied_model : (Hint.column 17).verify first second = true := by
  apply Hint.test
  decide +kernel

#eval compareBudgets first (of quiet) [0,10]
#eval compareBudgets first second [0,17,1,50]
#eval compareBudgets (of quiet) (of (pulse 4096)) (List.replicate 64 64)
#eval compareBudgets (of quiet) (of (pulse 4096)) (List.replicate 65 64)
#eval compareBudgets (of quiet) (of quiet) (List.replicate 65 64)

end Cut

namespace Cut
open FreeMagma Identities

private theorem period_one :
    Valid (of quiet) (of quiet) := by
  apply positive (n := 1) (by decide)
  · intro x hx
    change x ∈ [quiet] at hx
    rw [List.mem_singleton.mp hx]
    exact fun _ => rfl
  · intro x hx
    change x ∈ [quiet] at hx
    rw [List.mem_singleton.mp hx]
    exact fun _ => rfl
  · rfl

theorem verified_result {p q : Problem} (s : Session p q) (n : Nat)
    (h : Hint) (done : (s.more n).answer = .witness h) :
    (Counter p q ∧ ¬ Valid p q) ∧ spent s.budget n (.witness h) = s.cost n :=
  ⟨verified (search_sound ((s.more n).exact_answer.symm.trans done)),
    done ▸ s.spent_eq n⟩

#print axioms verified_result

end Cut
