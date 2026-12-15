import Applications.Selection.CoordinateQueries

/-! Replaying a tree of adaptive reads against a new installation. -/
namespace Installation
open Applications.Selection.CoordinateQueries

variable {n : Nat} {A T : Type}

/-- Two adaptive computations need agree only on the coordinates both used. -/
theorem common {next : Protocol n A A} {x y : Fin n → A}
    {s t : Transcript n A} {a b : A} (left : Runs next x [] s a)
    (right : Runs next y [] t b)
    (agree : ∀ j ∈ s.map Prod.fst, j ∈ t.map Prod.fst → x j = y j) :
    s = t ∧ a = b := by
  let z := fun j => if j ∈ s.map Prod.fst then x j else y j
  have l : Runs next z [] s a := left.replay (by intro j h; simp [z, h])
  have r : Runs next z [] t b := right.replay (by
    intro j hj
    dsimp only [z]
    split
    · exact (agree j ‹_› hj).symm
    · rfl)
  exact l.deterministic r

/-- At each task either obtain an external value or query other tasks.
The task table fixes the code and the index of each possible dependency. -/
inductive Rule (n : Nat) (A T : Type) where
  | read (key : T)
  | compute (next : Protocol n A A) (input : Fin n → Fin n)

abbrev Plan (n : Nat) (A T : Type) := Fin n → Rule n A T

/-- A successful derivation with an upper bound on the external inputs read.
Only indices actually consulted need a subderivation. -/
inductive Built (plan : Plan n A T) (env : T → A) (keys : List T) :
    Fin n → A → Prop where
  | read {i k} (source : plan i = .read k) (seen : k ∈ keys) :
      Built plan env keys i (env k)
  | compute {i next input answers trace value}
      (rule : plan i = .compute next input)
      (run : Runs next answers [] trace value)
      (inputs : ∀ j ∈ trace.map Prod.fst, Built plan env keys (input j) (answers j)) :
      Built plan env keys i value

namespace Built

variable {plan : Plan n A T} {env other : T → A} {keys extra : List T}
    {i : Fin n} {a b : A}

theorem replay (old : Built plan env keys i a)
    (stable : ∀ k ∈ keys, env k = other k) : Built plan other keys i a := by
  induction old with
  | read source seen => rw [stable _ seen]; exact .read source seen
  | compute rule run _ ih => exact .compute rule run ih

theorem unique (old : Built plan env keys i a) (fresh : Built plan env extra i b) :
    a = b := by
  induction old generalizing b with
  | read source seen =>
    cases fresh with
    | read source' _ => cases Rule.read.inj (source.symm.trans source'); rfl
    | compute rule _ _ => cases source.symm.trans rule
  | compute rule run _ ih =>
    cases fresh with
    | read source _ => cases rule.symm.trans source
    | compute rule' run' inputs' =>
      obtain ⟨rfl, rfl⟩ := Rule.compute.inj (rule.symm.trans rule')
      exact (common run run' fun j hj hj' => ih j hj (inputs' j hj')).2

theorem reuse (old : Built plan env keys i a)
    (same : keys.map env = keys.map other)
    (fresh : Built plan other extra i b) : a = b :=
  (old.replay (List.map_inj_left.mp same)).unique fresh

end Built
end Installation
