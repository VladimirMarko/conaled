import ListAnswer
import Controls

namespace HistoryFamily
open Histories Branches AuthorText SquareKit.Author

theorem ordered_tree (x : Tree) (xs : Runs) :
    realize x ordered (user_push red) (user_push blue) collect [] xs = successes x ++ xs := by
  unfold realize
  induction x generalizing xs with
  | dead => rfl
  | leaf b w => simp [evalTree,collect,act_full,successes]
  | fork x y ih jh =>
    rw [successes,List.append_assoc]
    exact (ih _).trans (congrArg (successes x ++ ·) (jh xs))

theorem ordered_eq {p : Family} (hp : Uniform p) :
    raw (p ordered) = successes (observe p) := by
  have e := ordered_tree (observe p) []
  rwa [recover hp,List.append_nil] at e

def Transfers (A : Algebra) : Prop :=
  ∀ p q : Family, Uniform p → Uniform q → raw (p ordered) = raw (q ordered) →
    ∀ s t k w, p A s t k w = q A s t k w

theorem transfers_iff (A : Algebra) : Transfers A ↔ Laws A := by
  rw [← all_iff]
  constructor
  · intro h k x y e
    have step := h (realize x) (realize y) (uniform (built x)) (uniform (built y))
    have same : raw (realize x ordered) = raw (realize y ordered) := by
      rwa [ordered_eq (uniform (built x)),ordered_eq (uniform (built y)),section_tree,section_tree]
    simpa [realize,act_full] using step same (user_push red) (user_push blue) k []
  · intro h p q hp hq e s t k w
    rw [ordered_eq hp,ordered_eq hq] at e
    have step := h (fun b u => k b (act s t w u)) (observe p) (observe q) e
    rw [← recover hp,← recover hq]
    exact step

def demo : Family := fun A => user_demo A.R A.join

theorem demo_built : Built demo :=
  Built.alt (Built.seq (f := fun b A => user_pub A.R b) (.priv red) Built.pub) (.pub red)

theorem ordered_laws : Laws ordered :=
  ⟨{left_id := fun _ => rfl, right_id := fun _ => rfl},⟨fun _ _ _ => rfl⟩⟩

theorem fold_rebuild (xs : Runs) (k : Observer) (ys : Runs) :
    evalTree ordered k (rebuild xs) ys = fold k xs ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    exact congrArg (k a.2 a.1) ih

theorem demo_replay (s t : Word → Word) (k : Observer) (w : Word) (ys : Runs) :
    evalTree ordered (prefixed s t k w) (rebuild (successes (observe demo))) ys =
      exampleTerm s t k w ys := by
  rw [fold_rebuild,← ordered_eq (uniform demo_built)]
  exact (replay exampleTerm (user_member Answer id (user_cat Runs)) s t k w ys).symm

end HistoryFamily
