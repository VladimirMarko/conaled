import TreeControls

/-! When can the observer forget failed branches and association? -/
namespace HistoryFamily
open Histories Branches AuthorText SquareKit.Author

def successes : Tree → Runs
  | .dead => []
  | .leaf b w => [(w,b)]
  | .fork x y => successes x ++ successes y

def rebuild : Runs → Tree
  | [] => .dead
  | (w,b)::xs => .fork (.leaf b w) (rebuild xs)

theorem successes_rebuild (xs : Runs) : successes (rebuild xs) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [rebuild,successes,ih]

variable (A : Algebra) (k : user_K A.R)

def Factors : Prop :=
  ∀ x y, successes x = successes y → evalTree A k x = evalTree A k y

/-- The partial laws only refer to values the observer can produce. -/
structure OnAnswers : Prop where
  left (x : Tree) : A.join A.zero (evalTree A k x) = evalTree A k x
  right (x : Tree) : A.join (evalTree A k x) A.zero = evalTree A k x
  assoc (x y z : Tree) :
    A.join (A.join (evalTree A k x) (evalTree A k y)) (evalTree A k z) =
      A.join (evalTree A k x) (A.join (evalTree A k y) (evalTree A k z))

theorem eval_append (h : OnAnswers A k) (xs ys : Runs) :
    evalTree A k (rebuild (xs ++ ys)) =
      A.join (evalTree A k (rebuild xs)) (evalTree A k (rebuild ys)) := by
  induction xs with
  | nil => exact (h.left _).symm
  | cons x xs ih =>
    rw [List.cons_append,rebuild,evalTree,ih]
    exact (h.assoc (.leaf x.2 x.1) (rebuild xs) (rebuild ys)).symm

theorem eval_rebuild (h : OnAnswers A k) (x : Tree) :
    evalTree A k (rebuild (successes x)) = evalTree A k x := by
  induction x with
  | dead => rfl
  | leaf b w => exact h.right (.leaf b w)
  | fork x y ih jh => rw [successes,eval_append A k h,ih,jh,evalTree]

theorem factors_iff : Factors A k ↔ OnAnswers A k := by
  constructor
  · intro h
    exact ⟨fun x => h (.fork .dead x) x rfl,
      fun x => h (.fork x .dead) x (List.append_nil _),
      fun x y z => h (.fork (.fork x y) z) (.fork x (.fork y z)) (List.append_assoc ..)⟩
  · intro h x y e
    rw [← eval_rebuild A k h x,← eval_rebuild A k h y,e]

def Laws : Prop := Std.LawfulIdentity A.join A.zero ∧ Std.Associative A.join

theorem on_answers (h : Laws A) : OnAnswers A k :=
  ⟨fun _ => h.1.left_id _, fun _ => h.1.right_id _, fun _ _ _ => h.2.assoc ..⟩

def three (x y z : A.R) : user_K A.R :=
  fun b w => if b then y else if w = [] then x else z

theorem all_iff : (∀ k, Factors A k) ↔ Laws A := by
  refine ⟨fun h => ?_,fun h k => (factors_iff A k).mpr (on_answers A k h)⟩
  have m := fun x y z => (factors_iff A (three A x y z)).mp (h _)
  exact ⟨{ left_id := fun x => (m x x x).left (.leaf false [])
           right_id := fun x => (m x x x).right (.leaf false []) },
    ⟨fun x y z => (m x y z).assoc (.leaf false []) (.leaf true []) (.leaf false [true])⟩⟩

end HistoryFamily
