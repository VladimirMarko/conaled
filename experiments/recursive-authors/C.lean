import Examples.JointExecution
import Examples.BranchExecution

namespace C

open SquareKit.GuardedStreams PartialLoop Examples.JointExecution

abbrev Pair := Nat × Nat

def step (p : Pair) : Pair := (p.2 + 1, p.1 + p.2)
def exchanged (p : Pair) : Pair := (p.2 + p.1, p.1 + 1)

def body (f : Pair → Pair) (a : Pair) : (Nat → Pair) → Nat → Pair :=
  cons a ∘ fun s => f ∘ s

theorem body_guarded (f : Pair → Pair) (a : Pair) : Guarded (body f a) :=
  guarded_comp_causal (cons_guarded a)
    (fun n _ _ h => congrArg f (h n (Nat.le_refl n)))

theorem without_delay : ¬ Guarded (fun s : Nat → Pair => step ∘ s) := by
  intro h
  have e := h 0 (fun _ => (0,0)) (fun _ => (0,1)) (fun i hi => (Nat.not_lt_zero i hi).elim)
  exact (by decide : (1 : Nat) ≠ 2) (congrArg Prod.fst e)

theorem agreement (n : Nat) :
    Prod.swap (solve (body step (2,5)) (2,5) n) =
      solve (body exchanged (5,2)) (5,2) n := by
  apply congrFun (map_solution (body_guarded step (2,5)) (body_guarded exchanged (5,2))
    Prod.swap (2,5) (5,2) ?_) n
  intro s
  funext i
  cases i <;> rfl

theorem at_index (f : Pair → Pair) (a : Pair) (n : Nat) :
    run (advance f) (n+1) (.inr (n,a)) = .inl (solve (body f a) a n) := by
  have eq : (fun i : Nat => f^[i] a) = solve (body f a) a := by
    apply SquareKit.GuardedStreams.unique (body_guarded f a)
    funext i
    cases i with
    | zero => rfl
    | succ i => exact Function.iterate_succ_apply' f i a
  rw [advance_correct, ← eq]

theorem both (n : Nat) :
    run (advance step) (n+1) (.inr (n,2,5)) = .inl (solve (body step (2,5)) (2,5) n) ∧
    run (advance exchanged) (n+1) (.inr (n,5,2)) =
      .inl (solve (body exchanged (5,2)) (5,2) n) :=
  ⟨at_index _ _ _, at_index _ _ _⟩

-- The first three updates give (6,7), (8,13), (14,21).
example :
    run (advance step) 4 (.inr (3,2,5)) = .inl (14,21) ∧
    run (advance exchanged) 4 (.inr (3,5,2)) = .inl (21,14) := by
  obtain ⟨h, k⟩ := both 3
  have e : solve (body step (2,5)) (2,5) 3 = (14,21) :=
    Sum.inl.inj (h.symm.trans (advance_correct step (2,5) 3))
  rw [← agreement 3, e] at k
  rw [e] at h
  exact ⟨h, k⟩

open Examples.BranchExecution

def mirror : Tree → Tree
  | .leaf n => .leaf n
  | .fork l r => .fork (mirror r) (mirror l)

def reversed (op : Nat → Nat → Nat) := fun x y => op y x

-- Each fork swaps its operands twice, before applying the original operation.
theorem value_mirror (op : Nat → Nat → Nat) (t : Tree) :
    value (reversed op) (mirror t) = value op t := by
  induction t with
  | leaf => rfl
  | fork l r hl hr => simp only [mirror, value, reversed, hl, hr]

theorem execute (op : Nat → Nat → Nat) (t : Tree) :
    run (machine (reversed op)) (nodes (mirror t) + 1) (.inr (emit (mirror t) [], [])) =
      .inl [value op t] ∧
    run (dynamic (reversed op)) (visits (mirror t) + 1) (.inr ([some (mirror t)], [])) =
      .inl [value op t] := by
  rw [returns, dynamic_returns, value_mirror]
  exact ⟨rfl, rfl⟩

def sample := Tree.fork pair (.leaf 3)

example :
    digit 1 2 ≠ digit 2 1 ∧
    value digit (mirror sample) = 51 ∧ value digit (mirror sample) ≠ value digit sample ∧
    run (machine (reversed digit)) (nodes (mirror sample) + 1)
      (.inr (emit (mirror sample) [], [])) = .inl [123] ∧
    run (dynamic (reversed digit)) (visits (mirror sample) + 1)
      (.inr ([some (mirror sample)], [])) = .inl [123] :=
  ⟨by decide, rfl, by decide, execute digit sample⟩

end C
