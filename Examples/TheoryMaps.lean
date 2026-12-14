import Examples.TheoryReplay

/-! A typed simultaneous substitution need not map legal environments
to legal environments. Record the two components and check that separately. -/
namespace SquareKit.FiniteTheory
open FirstOrderCompiler

variable {n : Nat} {σ : Vocabulary}

namespace Change

def output (t : Program σ) : Change σ := ⟨.var (.there .here), t⟩

def comp (outer inner : Change σ) : Change σ :=
  ⟨substitute outer.state inner.state inner.pick, substitute outer.pick inner.state inner.pick⟩

def Valid (k : Value n → Nat) (M : Model n) (s : Change σ) : Prop :=
  ∀ x v : Value n, v.val < k x →
    (eval (meaning M) s.pick (((), x), v)).val <
      k (eval (meaning M) s.state (((), x), v))

instance (k : Value n → Nat) (M : Model n) (s : Change σ) : Decidable (s.Valid k M) := by
  unfold Valid
  infer_instance

variable {k : Value n → Nat} {M : Model n} {s t : Change σ}

theorem valid_iff : s.Valid k M ↔
    ∀ x v : Value n, v.val < k x → (run M s.pick x v).val < k (run M s.state x v) := by
  simp only [Valid, run_eq]

theorem valid_output (p : Program σ) : (output p).Valid k M ↔ Closed k M p := Iff.rfl

theorem Valid.comp (hs : s.Valid k M) (ht : t.Valid k M) : (s.comp t).Valid k M := by
  apply valid_iff.mpr
  intro x v hv
  simp only [Change.comp, run_substitute]
  exact valid_iff.mp hs _ _ (valid_iff.mp ht x v hv)

/-- The bound belongs to the new environment. -/
theorem Valid.reindex (h : s.Valid k M) {p : Program σ} (hp : Closed k M p)
    (x v : Value n) (hv : v.val < k x) :
    (run M (substitute p s.state s.pick) x v).val < k (run M s.state x v) := by
  rw [run_substitute, run_eq M p]
  exact hp _ _ (valid_iff.mp h x v hv)

/-- A sufficient condition to transport the result to the old bound. -/
theorem Valid.restrict (h : s.Valid k M) {p : Program σ} (hp : Closed k M p)
    (le : ∀ x v : Value n, v.val < k x → k (run M s.state x v) ≤ k x) :
    Closed k M (substitute p s.state s.pick) := by
  intro x v hv
  rw [← run_eq]
  exact Nat.lt_of_lt_of_le (h.reindex hp x v hv) (le x v hv)

end Change

namespace Query

def models (q : Query n σ) : List (Model n) := q.source :: (q.middle ++ [q.target])

def names (q : Query n σ) : List String :=
  q.route.start :: (q.route.middle ++ [q.route.finish])

def Across (q : Query n σ) (s : Change σ) : Prop :=
  ∀ M ∈ q.models, s.Valid q.limit M

instance (q : Query n σ) (s : Change σ) : Decidable (q.Across s) := by
  unfold Across
  infer_instance

def Pipeline (q : Query n σ) : Prop :=
  Chain σ (view q.labels) q.target q.source q.middle ∧ q.Across (.output q.term)

instance (q : Query n σ) : Decidable q.Pipeline := by
  letI := decideChain σ (view q.labels) q.target q.source q.middle
  unfold Pipeline
  infer_instance

theorem pipeline_iff (q : Query n σ) : q.Pipeline ↔
    q.Requirements ∧ ∀ M ∈ q.middle, Closed q.limit M q.term := by
  simp only [Pipeline, Across, models, List.forall_mem_cons, List.forall_mem_append,
    List.not_mem_nil, false_implies, implies_true, and_true, Change.valid_output, Requirements]
  tauto

theorem Pipeline.guarantee {q : Query n σ} (h : q.Pipeline) : q.Guarantee :=
  q.guarantee ((q.pipeline_iff.mp h).1)

end Query
end SquareKit.FiniteTheory
