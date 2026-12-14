import Examples.TheoryFactor

/-! Replay the same named request with a supplied or derived operation table.
A failed proposal can be retried using the ordinary decision procedure. -/
namespace SquareKit.FiniteTheory.Factor
open FirstOrderCompiler

variable {n : Nat} {σ : Vocabulary}

instance (o : View n) (f : Table) (M : Model n) (s : Symbol) : Decidable (Fits o f M s) := by
  rcases s with ⟨name, a⟩
  cases a with
  | nullary =>
    exact decidable_of_iff
      (o (applyTable M ⟨name, .nullary⟩ ()) = f ⟨name, .nullary⟩ ())
      ⟨fun h _ => h, fun h => h ()⟩
  | unary =>
    exact inferInstanceAs (Decidable (∀ x : Value n,
      o (applyTable M ⟨name, .unary⟩ x) = f ⟨name, .unary⟩ (o x)))
  | binary =>
    exact decidable_of_iff
      (∀ x y : Value n, o (applyTable M ⟨name, .binary⟩ (x,y)) = f ⟨name, .binary⟩ (o x, o y))
      ⟨fun h x => h x.1 x.2, fun h x y => h (x,y)⟩

instance (σ : Vocabulary) (o : View n) (f : Table) (R L : Model n) (ms : List (Model n)) :
    Decidable (All σ o f R L ms) := by
  unfold All Matches
  infer_instance

/-- The original endpoint checks are independent of any proposed labels. -/
def Check (q : Query n σ) (f : Table) : Prop :=
  All σ (view q.labels) f q.target q.source q.middle ∧
  Closed q.limit q.source q.term ∧ Closed q.limit q.target q.term

instance (q : Query n σ) (f : Table) : Decidable (Check q f) := by
  unfold Check
  infer_instance

theorem sufficient (q : Query n σ) (f : Table) (h : Check q f) : q.Requirements :=
  ⟨chain h.1, h.2⟩

theorem check_iff (q : Query n σ) :
    Check q (derive (view q.labels) q.source) ↔ q.Requirements := by
  unfold Check Query.Requirements
  rw [chain_iff]

/-- Keys store only the used labels, with arity read from the list length. -/
abbrev Rows := List ((String × List Nat) × Nat)

def key : (a : Arity) → Val Nat a.input → List Nat
  | .nullary, _ => []
  | .unary, x => [x]
  | .binary, (x,y) => [x,y]

def supplied (rs : Rows) : Table :=
  fun s x => (rs.lookup (s.name, key s.arity x)).getD 0

def test (src route program : String) (proposal : Option Rows) : Bool :=
  match request src route program with
  | .error _ => false
  | .ok p =>
    let q := p.2.2
    decide (Check q (match proposal with
      | some rs => supplied rs
      | none => derive (view q.labels) q.source))

variable (src route program : String)

theorem sound (proposal : Option Rows) (h : test src route program proposal = true) :
    Certified src route program := by
  apply certify
  unfold test at h
  unfold Obligations
  revert h
  cases request src route program with
  | error => exact fun e => False.elim (Bool.false_ne_true e)
  | ok p => exact fun e => sufficient p.2.2 _ (of_decide_eq_true e)

theorem derived_iff : test src route program none = true ↔ Certified src route program := by
  refine ⟨sound src route program none, fun h => ?_⟩
  have e := h.evidence
  unfold Obligations at e
  unfold test
  revert e
  cases request src route program with
  | error => exact False.elim
  | ok p => exact fun h => decide_eq_true ((check_iff p.2.2).mpr h)

def retry (rs : Rows) : Bool :=
  test src route program (some rs) || decide (Obligations src route program)

theorem retry_iff (rs : Rows) : retry src route program rs = true ↔ Certified src route program := by
  rw [retry, Bool.or_eq_true, decide_eq_true_eq]
  exact ⟨fun h => h.elim (sound src route program _) (certify src route program),
    fun h => .inr h.evidence⟩

end SquareKit.FiniteTheory.Factor
