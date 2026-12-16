import Capture

namespace Installation
open Applications.Selection.CoordinateQueries

variable {n : Nat} {A B : Type}

/-- No result on an unknown cell or exhausted budget.
A known absence can be represented by an element of A. -/
def drive (next : Protocol n A B) (cells : Fin n → Option A)
    (history : Transcript n A) : Nat → Option (Transcript n A × B)
  | 0 => none
  | k + 1 => match next history with
    | .inl b => some ([], b)
    | .inr i => do
      let a ← cells i
      let (trace, b) ← drive next cells ((i, a) :: history) k
      return ((i, a) :: trace, b)

variable {next : Protocol n A B} {cells : Fin n → Option A}
    {history trace : Transcript n A} {b : B} {k : Nat} {x : Fin n → A}

theorem covered (h : drive next cells history k = some (trace,b))
    (extendsInput : ∀ i a, cells i = some a → x i = a) :
    Runs next x history trace b := by
  induction k generalizing history trace with
  | zero => simp [drive] at h
  | succ k ih =>
    rw [drive] at h
    split at h
    · cases h
      exact .done ‹_›
    · rename_i i dec
      cases read : cells i with
      | none => simp [read] at h
      | some a =>
        cases rest : drive next cells ((i,a)::history) k with
        | none => simp [read,rest] at h
        | some p =>
          rcases p with ⟨t,v⟩
          simp [read,rest] at h
          rcases h with ⟨rfl,rfl⟩
          have r := ih rest
          rw [← extendsInput i a read] at r ⊢
          exact .query dec r

/-- Recheck the recorded observations in the new snapshot, including misses. -/
def agrees [DecidableEq A] (cells : Fin n → Option A) (trace : Transcript n A) : Bool :=
  trace.all fun (i,a) => decide (cells i = some a)

theorem complete (run : Runs next x history trace b)
    (known : ∀ i ∈ trace.map Prod.fst, cells i = some (x i))
    (enough : trace.length < k) :
    drive next cells history k = some (trace,b) := by
  induction run generalizing k with
  | done decision =>
    cases k with
    | zero => omega
    | succ => simp [drive,decision]
  | query decision _ ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [List.map_cons,List.mem_cons] at known
      simp only [List.length_cons] at enough
      rw [drive,decision]
      simp [known _ (.inl rfl), ih (fun i hi => known i (.inr hi)) (Nat.lt_of_succ_lt_succ enough)]

theorem hit [DecidableEq A] (run : Runs next x history trace b)
    (checked : agrees cells trace = true) (enough : trace.length < k) :
    drive next cells history k = some (trace,b) := by
  let y := fun i => (cells i).getD (x i)
  simp only [agrees,List.all_eq_true,decide_eq_true_eq] at checked
  have known : ∀ i ∈ trace.map Prod.fst, cells i = some (x i) := by
    intro i hi
    obtain ⟨⟨j,a⟩,h,rfl⟩ := List.mem_map.mp hi
    exact (checked (j,a) h).trans (congrArg some (run.answers j a h))
  have same : ∀ i ∈ trace.map Prod.fst, x i = y i := by
    intro i hi
    simp [y, known i hi]
  exact complete (run.replay same)
    (fun i hi => (known i hi).trans (congrArg some (same i hi))) enough

end Installation
