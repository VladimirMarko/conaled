import Examples.IntermediateTrace

/-! A specified witness can be checked locally. Search order and uniqueness
are additional, independently replayable claims. -/
namespace SquareKit.FiniteTheory.Comparison

inductive Demand where
  | supplied
  | ascending
  | descending
  | unique

namespace Query

def visits (q : Query) := q.path.visits q.x q.v q.y q.w q.term

def Reports (q : Query) (o : Visit) := q.path.Reports q.x q.v q.y q.w q.term o

theorem mem_visits (q : Query) (o : Visit) : o ∈ q.visits ↔ q.Reports o :=
  Path.mem_visits ..

def Accepts (q : Query) (o : Visit) : Demand → Prop
  | .supplied => q.path.Local q.x q.v q.y q.w q.term o
  | .ascending => q.visits.head? = some o
  | .descending => q.visits.reverse.head? = some o
  | .unique => o ∈ q.visits ∧ ∀ r ∈ q.visits, r = o

instance (q : Query) (o : Visit) (d : Demand) : Decidable (q.Accepts o d) := by
  cases d <;> unfold Accepts <;> infer_instance

theorem selected {q : Query} {o : Visit} {d : Demand} (h : q.Accepts o d) : q.Reports o := by
  apply (q.mem_visits o).mp
  cases d with
  | supplied => exact (q.mem_visits o).mpr ((Path.local_iff ..).mp h)
  | ascending => exact List.mem_of_mem_head? h
  | descending => exact List.mem_reverse.mp (List.mem_of_mem_head? (l := q.visits.reverse) h)
  | unique => exact h.1

theorem unique_iff (q : Query) (o : Visit) :
    q.Accepts o .unique ↔ q.Reports o ∧ ∀ r, q.Reports r → r = o := by
  simp only [Accepts, mem_visits]

end Query

structure Receipt where
  demand : Demand
  visit : Visit
  left : Nat
  right : Nat

namespace Query

def Confirms (q : Query) (r : Receipt) : Prop :=
  q.path.Laws q.vocabulary ∧ q.path.Ranges q.term ∧ q.Endpoints ∧
  q.first.val = r.left ∧ q.second.val = r.right ∧ q.Accepts r.visit r.demand

instance (q : Query) (r : Receipt) : Decidable (q.Confirms r) := by
  unfold Confirms
  infer_instance

theorem confirms_iff (q : Query) (r : Receipt) :
    q.Confirms r ↔ q.Checks (.success r.left r.right) ∧ q.Accepts r.visit r.demand := by
  rw [Checks]
  constructor
  · rintro ⟨laws,ranges,h,l,k,ok⟩
    refine ⟨⟨laws,ranges,⟨h.1,h.2,?_⟩,l,k⟩,ok⟩
    have e := selected ok
    unfold Reports at e
    revert e
    cases q.path with
    | direct => exact False.elim
    | through => exact fun ⟨z,u,b,_⟩ => ⟨z,u,b⟩
  · rintro ⟨⟨laws,ranges,h,l,k⟩,ok⟩
    exact ⟨laws,ranges,⟨h.1,h.2.1⟩,l,k,ok⟩

end Query

def confirmed (rs : List Row) (route program : String) (s : Sample) (r : Receipt) : Bool :=
  match requestRows rs route program s with
  | .error _ => false
  | .ok q => decide (q.Confirms r)

structure Traced (src : String) (rs : List Row) (route program : String) (s : Sample)
    (r : Receipt) : Prop where
  source : rows src = rs
  endpoints : Verified src route program s (.success r.left r.right)
  trace : match request src route program s with
    | .error _ => False
    | .ok q => q.Accepts r.visit r.demand ∧
        q.path.Followed q.x q.v q.y q.w q.term r.visit

theorem traced {src : String} {rs : List Row} {route program : String}
    {s : Sample} {r : Receipt} (e : rows src = rs)
    (h : confirmed rs route program s r = true) : Traced src rs route program s r := by
  refine ⟨e, (checkRows_iff e ..).mp ?_, ?_⟩
  · unfold confirmed at h
    unfold checkRows
    revert h
    cases requestRows rs route program s with
    | error => exact id
    | ok q =>
      intro h
      exact decide_eq_true ((q.confirms_iff r).mp (of_decide_eq_true h)).1
  · unfold confirmed at h
    unfold request
    rw [e]
    revert h
    cases requestRows rs route program s with
    | error => exact Bool.false_ne_true
    | ok q =>
      intro h
      obtain ⟨ok,sel⟩ := (q.confirms_iff r).mp (of_decide_eq_true h)
      exact ⟨sel,Path.followed _ _ _ _ _ ok.1 ok.2.1 (Query.selected sel)⟩

end SquareKit.FiniteTheory.Comparison
