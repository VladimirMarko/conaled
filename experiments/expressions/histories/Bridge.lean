import Expanded
import Branches

/-! Instantiate the authored rules with right folds over ordered successful runs.
The formation rule quantifies over predicates on semantic functions. -/
namespace Histories
open SquareKit.Author AuthorText Branches

theorem push_eq (b : Letter) (w : Word) : user_push b w = w ++ [b] := rfl

abbrev Erased (w v : Word) : Prop := user_erases w v

theorem erases_iff (w v : List Bool) : Erased w v ↔ w.filter id = v := by
  constructor
  · intro h
    apply h (fun x y => x.filter id = y) rfl
    · intro u v e
      simp [push_eq, List.filter_append, red, e]
    · intro u v e
      simp [push_eq, List.filter_append, blue, e]
  · rintro rfl
    induction w using List.reverseRecOn with
    | nil => exact user_start
    | append_singleton w b ih =>
      cases b
      · rw [List.filter_append]
        simpa [push_eq, red] using user_privateStep w _ ih
      · rw [List.filter_append]
        simpa [push_eq, blue] using user_publicStep w _ ih

abbrev Answer := Runs → Runs
abbrev Experiment := user_Term Answer
abbrev Observer := user_K Answer
abbrev Generated (p : Experiment) : Prop := user_Generated Answer id (user_cat Runs) p

def collect : Observer := fun b w xs => (w,b) :: xs
def fold (k : Observer) (xs : Runs) (ys : Runs) : Runs :=
  xs.foldr (fun wb acc => k wb.2 wb.1 acc) ys

/-- Each continuation acts by folding over the results of ordinary collection. -/
def Represented (p : Experiment) : Prop :=
  ∀ s t w (k : Observer) ys, p s t k w ys = fold k (p s t collect w []) ys

private theorem fold_fold (xs : Runs) (f : Bool → Word → Runs) (k : Observer) (ys : Runs) :
    fold k (fold (fun b w tail => f b w ++ tail) xs []) ys =
      fold (fun b w acc => fold k (f b w) acc) xs ys := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    simp only [fold, List.foldr_cons, List.foldr_append] at *
    rw [ih]

theorem fold_collect (xs ys : Runs) : fold collect xs ys = xs ++ ys := by
  induction xs with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons a) ih

theorem represented (p : Experiment) (g : Generated p) : Represented p := by
  apply g Represented
  · intro x s t w k ys; rfl
  · intro x s t w k ys; rfl
  · intro x s t w k ys; rfl
  · intro s t w k ys; rfl
  · intro a b ha hb s t w k ys
    change a s t k w (b s t k w ys) = fold k (a s t collect w (b s t collect w [])) ys
    rw [ha s t w collect, fold_collect, ha s t w k, hb s t w k]
    simp only [fold, List.foldr_append]
  · intro a f ha hf s t w k ys
    change a s t (fun b => f b s t k) w ys =
      fold k (a s t (fun b => f b s t collect) w []) ys
    rw [ha s t w (fun b => f b s t k) ys, ha s t w (fun b => f b s t collect)]
    have e (b) (u) (acc) : f b s t collect u acc = f b s t collect u [] ++ acc := by
      rw [hf b s t u collect acc, fold_collect]
    have E : (fun b => f b s t collect) =
        (fun b u acc => f b s t collect u [] ++ acc) := funext fun b =>
      funext fun u => funext (e b u)
    rw [E, fold_fold]
    exact congrArg (fun h => fold h (a s t collect w []) ys)
      (funext fun b => funext fun u => funext (hf b s t u k))

def filtered : Observer := fun b w xs => (w.filter id, b) :: xs

private theorem folded (xs : Runs) : fold filtered xs [] = hide xs := by
  induction xs with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons (a.1.filter id, a.2)) ih

def raw (p : Experiment) := p (user_push red) (user_push blue) collect [] []
def publicOnly (p : Experiment) := p user_skip (user_push blue) collect [] []

/-- Use the author’s simulation to compare two actual collections of successes. -/
theorem observation (p : Experiment) (g : Generated p) : hide (raw p) = publicOnly p := by
  have h : user_close Answer user_erases filtered collect := by
    intro b u v e
    have eq := (erases_iff u v).mp e
    exact congrArg (fun t => fun xs : Runs => (t,b) :: xs) eq
  have agree := user_allGenerated Answer id (user_cat Runs) p g filtered collect h [] [] user_start
  unfold raw publicOnly
  rw [← folded, ← represented p g (user_push red) (user_push blue) [] filtered []]
  exact congrFun agree []

end Histories
