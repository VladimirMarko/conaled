import Uniform

/-! The free answer algebra records ordered forks and dead branches. -/
namespace HistoryFamily
open Histories Branches AuthorText SquareKit.Author

inductive Tree
  | dead
  | leaf (b : Bool) (w : Word)
  | fork (x y : Tree)
  deriving DecidableEq

def free : Algebra := ⟨Tree, .dead, Tree.fork⟩

def observe (p : Family) : Tree :=
  p free (user_push red) (user_push blue) Tree.leaf []

def evalTree (A : Algebra) (k : user_K A.R) : Tree → A.R
  | .dead => A.zero
  | .leaf b w => k b w
  | .fork x y => A.join (evalTree A k x) (evalTree A k y)

def realize (x : Tree) : Family := fun A s t k w =>
  evalTree A (fun b u => k b (act s t w u)) x

theorem recover {p : Family} (h : Uniform p) : realize (observe p) = p := by
  funext A s t k w
  apply h free A (fun x y => evalTree A (fun b u => k b (act s t w u)) x = y)
    rfl (fun _ _ _ _ e f => congrArg₂ A.join e f)
    (fun u v => act s t w u = v) (user_push red) (user_push blue) s t
    _ _ Tree.leaf k _ [] w rfl
  · rintro u _ rfl
    simp [push_eq,act,List.foldl_append,red]
  · rintro u _ rfl
    simp [push_eq,act,List.foldl_append,blue]
  · rintro b u _ rfl; rfl

theorem section_tree (x : Tree) : observe (realize x) = x := by
  unfold observe realize
  induction x with
  | dead => rfl
  | leaf b w => simp [evalTree,act_full]
  | fork _ _ ih jh => exact congrArg₂ Tree.fork ih jh

theorem leaf_built (b : Bool) (w : Word) : Built (realize (.leaf b w)) := by
  induction w with
  | nil => exact .val b
  | cons e w ih =>
    cases e
    · exact Built.seq (f := fun _ => realize (.leaf b w)) (.priv true) (fun _ => ih)
    · exact Built.seq (f := fun _ => realize (.leaf b w)) (.pub true) (fun _ => ih)

theorem built (x : Tree) : Built (realize x) := by
  induction x with
  | dead => exact .stop
  | leaf b w => exact leaf_built b w
  | fork _ _ ih jh => exact Built.alt ih jh

theorem uniform_iff (p : Family) : Uniform p ↔ Built p :=
  ⟨fun h => recover h ▸ built (observe p), uniform⟩

theorem tree_iff {p q : Family} (hp : Uniform p) (hq : Uniform q) :
    observe p = observe q ↔ p = q :=
  ⟨fun e => (recover hp).symm.trans ((congrArg realize e).trans (recover hq)), congrArg observe⟩

end HistoryFamily
