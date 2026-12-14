import Examples.TheoryMaps

/-! Explicit requests for stronger contracts, indexed by the file and names. -/
namespace SquareKit.FiniteTheory

inductive Contract where
  | endpoints
  | pipeline
  | map

variable {n : Nat} {σ : Vocabulary}

structure Inspection (n : Nat) (σ : Vocabulary) where
  query : Query n σ
  change : Change σ

def task (contract : Contract) (b : Book n σ) (edge program : String) :
    Except String (Inspection n σ) := do
  let q ← resolve b edge program
  match contract with
  | .endpoints | .pipeline => return ⟨q, .output q.term⟩
  | .map =>
    let some s := b.changes.lookup program | throw s!"{program} is not a substitution"
    return ⟨q, s⟩

def inspectFile (contract : Contract) (src edge program : String) :
    Except String (Σ n σ, Inspection n σ) := do
  let ⟨n, σ, b⟩ ← parse src
  return ⟨n, σ, ← task contract b edge program⟩

def Inspection.Valid (contract : Contract) (t : Inspection n σ) : Prop :=
  match contract with
  | .endpoints => t.query.Requirements
  | .pipeline => t.query.Pipeline
  | .map => t.query.Across t.change

instance (contract : Contract) (t : Inspection n σ) : Decidable (t.Valid contract) := by
  cases contract <;> unfold Inspection.Valid <;> infer_instance

def Required (contract : Contract) (src edge program : String) : Prop :=
  match inspectFile contract src edge program with
  | .error _ => False
  | .ok ⟨_, _, t⟩ => t.Valid contract

instance (contract : Contract) (src edge program : String) :
    Decidable (Required contract src edge program) := by
  unfold Required
  cases inspectFile contract src edge program with
  | error => exact isFalse id
  | ok p => exact inferInstanceAs (Decidable (p.2.2.Valid contract))

structure Admitted (contract : Contract) (src edge program : String) : Prop where
  evidence : Required contract src edge program

theorem Admitted.endpoint {src edge program : String}
    (h : Admitted .pipeline src edge program) : Certified src edge program := by
  apply certify
  have good := h.evidence
  unfold Required inspectFile at good
  unfold Obligations request
  revert good
  cases parse src with
  | error => exact id
  | ok data =>
    rcases data with ⟨n, σ, b⟩
    simp only [task, Except.bind, Bind.bind, Pure.pure, Except.pure]
    cases resolve b edge program with
    | error => exact id
    | ok q => exact fun valid => (q.pipeline_iff.mp valid).1

/-- A failed change names the particular occurrence of the model along
the route and records the input, transformed pair and target bound. -/
structure Witness where
  index : Nat
  name : String
  x : Nat
  v : Nat
  y : Nat
  w : Nat
  bound : Nat

def Inspection.action (job : Inspection n σ) : Contract → Change σ
  | .endpoints | .pipeline => .output job.query.term
  | .map => job.change

def Inspection.models (job : Inspection n σ) : Contract → List (Model n)
  | .endpoints => [job.query.source, job.query.target]
  | .pipeline | .map => job.query.models

def Inspection.names (job : Inspection n σ) : Contract → List String
  | .endpoints => [job.query.route.start, job.query.route.finish]
  | .pipeline | .map => job.query.names

theorem Inspection.Valid.across {job : Inspection n σ} {mode : Contract}
    (h : job.Valid mode) :
    ∀ m ∈ job.models mode, (job.action mode).Valid job.query.limit m := by
  cases mode with
  | endpoints =>
    simp only [models, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact h.2
  | pipeline => exact h.2
  | map => exact h

def Inspection.fails (job : Inspection n σ) (mode : Contract) (d : Witness) : Bool :=
  match (job.models mode)[d.index]? with
  | none => false
  | some m =>
    if hx : d.x < n+1 then
      if hv : d.v < n+1 then
        let x : Value n := ⟨d.x, hx⟩
        let v : Value n := ⟨d.v, hv⟩
        let y := FirstOrderCompiler.eval (meaning m) (job.action mode).state (((),x),v)
        let w := FirstOrderCompiler.eval (meaning m) (job.action mode).pick (((),x),v)
        decide ((job.names mode)[d.index]? = some d.name ∧
          d.v < job.query.limit x ∧ y.val = d.y ∧ w.val = d.w ∧
          job.query.limit y = d.bound ∧ d.bound ≤ d.w)
      else false
    else false

theorem Inspection.Valid.no_failure {job : Inspection n σ} {mode : Contract}
    (h : job.Valid mode) (d : Witness) : job.fails mode d = false := by
  unfold fails
  cases e : (job.models mode)[d.index]? with
  | none => rfl
  | some m =>
    dsimp only
    split
    · split
      · rename_i hx hv
        simp only [decide_eq_false_iff_not]
        rintro ⟨_, hi, _, hw, hb, bad⟩
        rw [← hb, ← hw] at bad
        exact Nat.not_lt_of_le bad
          (h.across m (List.mem_of_getElem? e) ⟨d.x, hx⟩ ⟨d.v, hv⟩ hi)
      · rfl
    · rfl

def mismatch (mode : Contract) (src edge program : String) (d : Witness) : Bool :=
  match inspectFile mode src edge program with
  | .error _ => false
  | .ok ⟨_, _, job⟩ => job.fails mode d

structure Failure (mode : Contract) (src edge program : String) (d : Witness) : Prop where
  evidence : mismatch mode src edge program d = true

theorem Failure.reject {mode : Contract} {src edge program : String} {d : Witness}
    (bad : Failure mode src edge program d) : ¬ Admitted mode src edge program := by
  intro accepted
  have h := accepted.evidence
  have f := bad.evidence
  unfold Required at h
  unfold mismatch at f
  revert f
  revert h
  cases inspectFile mode src edge program with
  | error => exact False.elim
  | ok p =>
    intro ok
    change p.2.2.fails mode d = true → False
    rw [Inspection.Valid.no_failure ok]
    exact Bool.false_ne_true

theorem Failure.reject_endpoint {src edge program : String} {d : Witness}
    (bad : Failure .endpoints src edge program d) : ¬ Certified src edge program := by
  intro accepted
  apply bad.reject
  constructor
  have ok := accepted.evidence
  unfold Obligations request at ok
  unfold Required inspectFile
  revert ok
  cases parse src with
  | error => exact id
  | ok data =>
    rcases data with ⟨n, σ, b⟩
    simp only [task, Except.bind, Bind.bind, Pure.pure, Except.pure]
    cases resolve b edge program <;> exact id

end SquareKit.FiniteTheory
