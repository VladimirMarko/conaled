import Forms

namespace D
open PartialLoop SquareKit.GuardedStreams Examples.JointExecution

abbrev Registers := Nat × Nat

def coupled : Forms.Clock Registers :=
  ⟨(2, 5), fun (x, y) => (y + 1, x + y)⟩

def exchanged : Forms.Clock Registers :=
  ⟨(5, 2), fun (x, y) => (y + x, x + 1)⟩

theorem guarded : Guarded coupled.eqn ∧ Guarded exchanged.eqn :=
  ⟨coupled.guarded, exchanged.guarded⟩

theorem swap_solution (n : Nat) :
    Prod.swap (solve coupled.eqn coupled.seed n) = solve exchanged.eqn exchanged.seed n := by
  have commute : ∀ s, Prod.swap ∘ coupled.eqn s = exchanged.eqn (Prod.swap ∘ s) := by
    intro s
    funext i
    cases i <;> rfl
  exact congrFun (map_solution guarded.1 guarded.2 Prod.swap coupled.seed exchanged.seed commute) n

theorem deliveries (n : Nat) :
    run (advance coupled.next) (n+1) (.inr (n, (2, 5))) =
      .inl (solve coupled.eqn coupled.seed n) ∧
    run (advance exchanged.next) (n+1) (.inr (n, (5, 2))) =
      .inl (solve exchanged.eqn exchanged.seed n) :=
  ⟨coupled.atTick n, exchanged.atTick n⟩

example :
    run (advance coupled.next) 4 (.inr (3, (2, 5))) = .inl (14, 21) ∧
    run (advance exchanged.next) 4 (.inr (3, (5, 2))) = .inl (21, 14) := by
  have h : solve coupled.eqn coupled.seed 3 = (14, 21) := by
    have e := (deliveries 3).1
    rw [advance_correct] at e
    exact (Sum.inl.inj e).symm.trans (by rfl)
  rw [(deliveries 3).1, (deliveries 3).2, ← swap_solution, h]
  exact ⟨rfl, rfl⟩

theorem missing_delay : ¬ Guarded (fun s => coupled.next ∘ s) := by
  intro h
  have bad := h 0 (fun _ => (0, 0)) (fun _ => (0, 1)) (by intro i hi; omega)
  have impossible : (1 : Nat) = 2 := congrArg Prod.fst bad
  contradiction

open Examples.BranchExecution

def mirror : Tree → Tree
  | .leaf n => .leaf n
  | .fork l r => .fork (mirror r) (mirror l)

def reversed (op : Examples.BranchExecution.Algebra) := fun x y => op y x

-- The two reversals cancel at each fork before any algebraic law is needed.
theorem value_mirror (op : Examples.BranchExecution.Algebra) (t : Tree) :
    value (reversed op) (mirror t) = value op t := by
  induction t with
  | leaf => rfl
  | fork l r hl hr => simp only [mirror, value, hl, hr, reversed]

theorem executions (op : Examples.BranchExecution.Algebra) (t : Tree) :
    run (machine (reversed op)) (nodes (mirror t)+1) (.inr (emit (mirror t) [], [])) =
      .inl [value op t] ∧
    run (dynamic (reversed op)) (visits (mirror t)+1) (.inr ([some (mirror t)], [])) =
      .inl [value op t] := by
  have h := Forms.foldBoth (reversed op) (mirror t)
  rw [value_mirror] at h
  exact h

def asymmetric := Tree.fork pair (.leaf 3)

example :
    run (machine (reversed digit)) 6 (.inr (emit (mirror asymmetric) [], [])) = .inl [123] ∧
    run (dynamic (reversed digit)) 8 (.inr ([some (mirror asymmetric)], [])) = .inl [123] :=
  executions digit asymmetric

example : value digit (mirror asymmetric) = 51 ∧
    value digit (mirror asymmetric) ≠ value digit asymmetric := by decide

end D
