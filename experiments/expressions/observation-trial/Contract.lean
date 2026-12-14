import Correspondence

/-! Common acceptance contract for both submissions. -/
namespace ChangeTrial
open SquareKit.Author AuthorText Branches Histories

abbrev Update := Word → Word

def Wanted (a b : Update) : Prop :=
  ∀ (R : Small) (z : R) (j : user_Join R) (p : user_Term R)
    (_ : user_Generated R z j p) (h : user_H)
    (_ : ∀ u v, h u v → h (user_push red u) (a v))
    (_ : ∀ u v, h u v → h (user_push blue u) (b v)),
    user_sim R h (p (user_push red) (user_push blue)) (p a b)

def project (a b : Update) (w : Word) := act a b [] w

def mapped (a b : Update) : Observer := fun x w xs => (project a b w,x) :: xs

theorem map_fold (a b : Update) (xs : Runs) :
    fold (mapped a b) xs [] = xs.map (fun x => (project a b x.1,x.2)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons (project a b x.1,x.2)) ih

theorem exact_runs (a b : Update) (h : Wanted a b) (p : Experiment) (g : Generated p) :
    p a b collect [] [] = (raw p).map (fun x => (project a b x.1,x.2)) := by
  let rel : Word → Word → Prop := fun x y => project a b x = y
  have r : ∀ u v, rel u v → rel (user_push red u) (a v) := by
    intro u v e
    change project a b u = v at e
    subst v
    simp [rel, project, push_eq, act, List.foldl_append, red]
  have s : ∀ u v, rel u v → rel (user_push blue u) (b v) := by
    intro u v e
    change project a b u = v at e
    subst v
    simp [rel, project, push_eq, act, List.foldl_append, blue]
  have c : user_close Answer rel (mapped a b) collect := by
    intro i u v e
    exact congrArg (fun w => fun tail : Runs => (w,i) :: tail) e
  have agree := h Answer id (user_cat Runs) p g rel r s (mapped a b) collect c [] [] rfl
  unfold raw
  rw [← map_fold, ← represented p g (user_push red) (user_push blue) [] (mapped a b) []]
  exact (congrFun agree []).symm

end ChangeTrial
