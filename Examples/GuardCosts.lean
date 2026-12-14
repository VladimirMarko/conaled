import Examples.GuardCriterion

namespace SquareKit.NativeBit.Semantics.Feeds.Guards
open FlagPacket FirstOrderCompiler StackMachine

/-- Logical cost of an early-exit traversal. Count each visited pair
and the number of calls of the expensive goal at that pair. -/
structure Work where
  answer : Bool
  visits : Nat
  calls : Nat
  deriving DecidableEq, Repr

def count {A : Type} (test : A → Bool) (calls : A → Nat) : List A → Work
  | [] => ⟨true, 0, 0⟩
  | x :: xs =>
    if test x then
      let w := count test calls xs
      ⟨w.answer, 1+w.visits, calls x+w.calls⟩
    else ⟨false, 1, calls x⟩

theorem counted {A : Type} (test : A → Bool) (calls : A → Nat) (xs : List A) :
    (count test calls xs).answer = xs.all test := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases e : test x <;> simp [count, e, ih]

theorem bounded {A : Type} (test : A → Bool) (xs : List A) :
    let w := count test (fun _ => 0) xs
    w.visits ≤ xs.length ∧ w.calls = 0 := by
  induction xs with
  | nil => exact ⟨le_rfl, rfl⟩
  | cons x xs ih =>
    cases e : test x <;> simp [count, e, ih.2]
    have := ih.1
    omega

variable {A B : Type} [DecidableEq A] [DecidableEq B]
  (active : Domain) (goal : Input → A) (obs : Input → B)

def scan : Work :=
  let same := fun e : Edge => active e.1 && active e.2 && decide (obs e.1 = obs e.2)
  count (fun e => !same e || decide (goal e.1 = goal e.2))
    (fun e => if same e then 2 else 0) (points.product points)

theorem scan_eq : (scan active goal obs).answer = direct active goal obs := by
  unfold scan
  rw [counted]
  apply Bool.eq_iff_iff.mpr
  have total : ∀ x y : Input, (x, y) ∈ points.product points := by
    rintro ⟨a, b⟩ ⟨c, d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  simp only [direct, List.all_eq_true, Prod.forall, total, covers, true_implies]

def consult (es : List Edge) : Work :=
  count (fun e => !(active e.1 && active e.2 && decide (obs e.1 = obs e.2))) (fun _ => 0) es

theorem consult_eq (es : List Edge) :
    (consult active obs es).answer = reuse active obs es := counted _ _ _

theorem reuse_cost (es : List Edge) :
    (consult active obs es).visits ≤ es.length ∧ (consult active obs es).calls = 0 :=
  bounded _ _

theorem capacity : (conflict goal).length ≤ 6 :=
  List.length_filter_le _ _

/-- The fairer baseline skips reflexive and reversed comparisons too. -/
def six : Work :=
  let same := fun e : Edge => active e.1 && active e.2 && decide (obs e.1 = obs e.2)
  count (fun e => !same e || decide (goal e.1 = goal e.2))
    (fun e => if same e then 2 else 0) pairs

theorem six_iff : (six active goal obs).answer = true ↔ Enough active goal obs := by
  unfold six
  rw [counted, ← reuse_iff]
  simp only [reuse, List.all_eq_true, Prod.forall, conflict_iff, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · rintro h a b c d ⟨p, ne⟩
    exact (h a b c d p).resolve_right ne
  · intro h a b c d p
    by_cases eq : goal (a, b) = goal (c, d)
    · exact Or.inr eq
    · exact Or.inl (h a b c d ⟨p, eq⟩)

end SquareKit.NativeBit.Semantics.Feeds.Guards
