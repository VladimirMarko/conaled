import Examples.RelationSource

/-! Claims concern one exact source, comparison, program and pair of
inputs. A positive claim also establishes universal preservation. -/
namespace SquareKit.FiniteTheory.Comparison

inductive Claim where
  | success (left right : Nat)
  | counter (left right : Nat)
  | absent | blocked

namespace Query

def first (q : Query) := run q.left.model q.term q.x q.v
def second (q : Query) := run q.right.model q.term q.y q.w

def Endpoints (q : Query) : Prop :=
  q.v.val < q.left.limit q.x ∧ q.w.val < q.right.limit q.y

instance (q : Query) : Decidable q.Endpoints := by
  unfold Endpoints
  infer_instance

def Related (q : Query) : Prop := q.path.relates q.x q.y ∧ q.path.relates q.v q.w

instance (q : Query) : Decidable q.Related := by
  unfold Related
  infer_instance

def Checks (q : Query) : Claim → Prop
  | .success l r => q.path.Laws q.vocabulary ∧ q.path.Ranges q.term ∧
      q.path.Admits q.x q.v q.y q.w ∧ q.first.val = l ∧ q.second.val = r
  | .counter l r => q.path.Admits q.x q.v q.y q.w ∧
      q.first.val < q.left.limit q.x ∧ q.second.val < q.right.limit q.y ∧
      ¬ q.path.relates q.first q.second ∧ q.first.val = l ∧ q.second.val = r
  | .absent => q.Endpoints ∧ ¬ q.Related
  | .blocked => q.Endpoints ∧ q.Related ∧ ¬ q.path.Connects q.x q.v q.y q.w

instance (q : Query) (c : Claim) : Decidable (q.Checks c) := by
  cases c <;> unfold Checks <;> infer_instance

def Meaning (q : Query) : Claim → Prop
  | .success l r =>
    Link.Preserves q.vocabulary q.path.relates q.left.model q.right.model ∧
    (∀ x v y w, q.path.Admits x v y w →
      q.path.Admits x (run q.left.model q.term x v) y (run q.right.model q.term y w)) ∧
    q.path.Admits q.x q.first q.y q.second ∧ q.path.relates q.first q.second ∧
    q.first.val = l ∧ q.second.val = r
  | .counter _ _ => ¬ Link.Preserves q.vocabulary q.path.relates q.left.model q.right.model
  | .absent | .blocked => ¬ q.path.Admits q.x q.v q.y q.w

theorem sound (q : Query) (c : Claim) (h : q.Checks c) : q.Meaning c := by
  cases c with
  | absent =>
    rw [Checks] at h
    exact fun a => h.2 (q.path.related _ _ _ _ a.2.2)
  | blocked =>
    rw [Checks] at h
    exact fun a => h.2.2 a.2.2
  | counter l r =>
    rw [Checks] at h
    obtain ⟨admitted, _, _, fails, _⟩ := h
    have pair := q.path.related _ _ _ _ admitted.2.2
    exact fun preserves => fails (preserves q.term _ _ _ _ pair.1 pair.2)
  | success l r =>
    rw [Checks] at h
    obtain ⟨laws, ranges, hv, outputs⟩ := h
    have all := fun x v y w => q.path.results x v y w q.term laws ranges
    have atInput := all _ _ _ _ hv
    exact ⟨q.path.preserves laws, all, atInput, (q.path.related _ _ _ _ atInput.2.2).2, outputs⟩

end Query

def Holds (src route program : String) (s : Sample) (c : Claim) : Prop :=
  match request src route program s with
  | .ok q => q.Checks c
  | .error _ => False

instance (src route program : String) (s : Sample) (c : Claim) :
    Decidable (Holds src route program s c) := by
  unfold Holds
  cases request src route program s <;> infer_instance

structure Verified (src route program : String) (s : Sample) (c : Claim) : Prop where
  checked : Holds src route program s c
  sound : match request src route program s with
    | .ok q => q.Meaning c
    | .error _ => False

theorem verify (src route program : String) (s : Sample) (c : Claim)
    (h : Holds src route program s c) : Verified src route program s c := by
  refine ⟨h, ?_⟩
  revert h
  unfold Holds
  cases request src route program s with
  | ok q => exact q.sound c
  | error => exact id

end SquareKit.FiniteTheory.Comparison
