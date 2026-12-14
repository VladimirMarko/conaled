import Examples.TheorySource

/-! Resolve a named comparison and distinguish preservation for all open
programs from closure of one selected program in the declared fibers. -/
namespace SquareKit.FiniteTheory
open FirstOrderCompiler

variable {n : Nat} {σ : Vocabulary}

structure Query (n : Nat) (σ : Vocabulary) where
  route : Route
  labels : List Nat
  source : Model n
  middle : List (Model n)
  target : Model n
  limit : Value n → Nat
  term : Program σ

def resolve (book : Book n σ) (route program : String) : Except String (Query n σ) := do
  let path ← fetch book.routes route
  return ⟨path, ← fetch book.views path.observation,
    ← fetch book.models path.start, ← path.middle.mapM (fetch book.models),
    ← fetch book.models path.finish, book.limit, ← fetch book.programs program⟩

def Chain (σ : Vocabulary) (o : View n) (R : Model n) : Model n → List (Model n) → Prop
  | L, [] => Laws σ o L R
  | L, M :: rest => Laws σ o L M ∧ Chain σ o R M rest

theorem Chain.preserves {L R : Model n} {o : View n} {ms : List (Model n)}
    (h : Chain σ o R L ms) : Preserves σ o L R := by
  induction ms generalizing L with
  | nil => exact Laws.preserves h
  | cons M rest ih =>
    rw [Chain] at h
    exact h.1.preserves.trans (ih h.2)

def Closed (limit : Value n → Nat) (M : Model n) (t : Program σ) : Prop :=
  ∀ x v : Value n, v.val < limit x → (eval (meaning M) t (((), x), v)).val < limit x

instance (k : Value n → Nat) (M : Model n) (t : Program σ) : Decidable (Closed k M t) := by
  unfold Closed
  infer_instance

namespace Query

def Requirements (q : Query n σ) : Prop :=
  Chain σ (view q.labels) q.target q.source q.middle ∧
    Closed q.limit q.source q.term ∧ Closed q.limit q.target q.term

def Guarantee (q : Query n σ) : Prop :=
  Preserves σ (view q.labels) q.source q.target ∧
  ∀ x v : Value n, v.val < q.limit x →
    (run q.source q.term x v).val < q.limit x ∧
    (run q.target q.term x v).val < q.limit x ∧
    view q.labels (run q.source q.term x v) = view q.labels (run q.target q.term x v)

theorem guarantee (q : Query n σ) (h : q.Requirements) : q.Guarantee := by
  have f := h.1.preserves
  refine ⟨f, fun x v hv => ⟨?_, ?_, f _ _ _ _ _ rfl rfl⟩⟩
  · rw [run_eq]; exact h.2.1 x v hv
  · rw [run_eq]; exact h.2.2 x v hv

end Query

def request (src route program : String) : Except String (Σ n σ, Query n σ) := do
  let ⟨n, σ, book⟩ ← parse src
  return ⟨n, σ, ← resolve book route program⟩

def Obligations (src route program : String) : Prop :=
  match request src route program with
  | .error _ => False
  | .ok ⟨_, _, q⟩ => q.Requirements

structure Certified (src route program : String) : Prop where
  evidence : Obligations src route program
  guarantee : match request src route program with
    | .error _ => False
    | .ok ⟨_, _, q⟩ => q.Guarantee

theorem certify (src route program : String) :
    Obligations src route program → Certified src route program := by
  intro h
  refine ⟨h, ?_⟩
  revert h
  unfold Obligations
  cases request src route program with
  | error => exact id
  | ok p => exact p.2.2.guarantee

def decideChain (σ : Vocabulary) (o : View n) (R : Model n) (L : Model n) :
    (ms : List (Model n)) → Decidable (Chain σ o R L ms)
  | [] => inferInstanceAs (Decidable (Laws σ o L R))
  | M :: rest =>
    letI := decideChain σ o R M rest
    inferInstanceAs (Decidable (Laws σ o L M ∧ Chain σ o R M rest))

instance (q : Query n σ) : Decidable q.Requirements := by
  letI := decideChain σ (view q.labels) q.target q.source q.middle
  unfold Query.Requirements
  infer_instance

instance (src route program : String) : Decidable (Obligations src route program) := by
  unfold Obligations
  cases request src route program with
  | error => exact isFalse id
  | ok p => exact inferInstanceAs (Decidable p.2.2.Requirements)


/-- A concrete distinguishing run. The two legal outputs are part of
the claim, even when several outputs share an observation. -/
def Query.different (q : Query n σ) (x v a b : Nat) : Bool :=
  if hx : x < n + 1 then
    if hv : v < n + 1 then
      let state : Value n := ⟨x, hx⟩
      let env := (((), state), (⟨v, hv⟩ : Value n))
      let l := eval (meaning q.source) q.term env
      let r := eval (meaning q.target) q.term env
      decide (v < q.limit state ∧ l.val = a ∧ r.val = b ∧ a < q.limit state ∧
        b < q.limit state ∧ view q.labels l ≠ view q.labels r)
    else false
  else false

theorem Query.agree (q : Query n σ) (h : q.Guarantee) (x v a b : Nat) :
    q.different x v a b = false := by
  unfold different
  split
  · split
    · rename_i hx hv
      have e := h.1 q.term ⟨x, hx⟩ ⟨v, hv⟩ ⟨x, hx⟩ ⟨v, hv⟩ rfl rfl
      rw [run_eq, run_eq] at e
      simp only [decide_eq_false_iff_not]
      exact fun d => d.2.2.2.2.2 e
    · rfl
  · rfl

def different (src route program : String) (x v a b : Nat) : Bool :=
  match request src route program with
  | .error _ => false
  | .ok ⟨_, _, q⟩ => q.different x v a b

theorem refute_at (src route program : String) (x v a b : Nat)
    (bad : different src route program x v a b = true) : ¬ Certified src route program := by
  intro h
  have hp := h.guarantee
  unfold different at bad
  revert bad
  revert hp
  cases request src route program with
  | error => exact False.elim
  | ok p =>
    intro valid
    change p.2.2.different x v a b = true → False
    rw [p.2.2.agree valid]
    exact Bool.false_ne_true

end SquareKit.FiniteTheory
