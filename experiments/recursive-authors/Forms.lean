import Examples.JointExecution
import Examples.BranchExecution

/-! Experimental elaborations for #1462. Each operation exposes its existing
Lean meaning so authors can state the same result with either vocabulary. -/
namespace Forms
open PartialLoop SquareKit.GuardedStreams Examples

structure Loop (S A : Type) where
  stop : S → Bool
  give : S → A
  recur : S → S

variable {S T A : Type}

def Loop.body (p : Loop S A) : Body S A S :=
  .branch (fun s => if p.stop s then .inl s else .inr s) (.done p.give) (.jump p.recur)

theorem Loop.move (p : Loop S A) (q : Loop T A) (f : S → T)
    (test : ∀ x, q.stop (f x) = p.stop x)
    (out : ∀ x, p.stop x = true → q.give (f x) = p.give x)
    (step : ∀ x, p.stop x = false → q.recur (f x) = f (p.recur x))
    (ns : List Nat) (s : S) :
    ns.foldl (fun z n => run q.body n z) (.inr (f s)) =
      Sum.map id f (run p.body ns.sum (.inr s)) := by
  rw [cuts]
  apply transport
  intro x
  cases h : p.stop x
  · simp [body, denote, test, h, step x h]
  · simp [body, denote, test, h, out x h]

structure Clock (A : Type) where
  seed : A
  next : A → A

def Clock.eqn (p : Clock A) (s : Stream A) := cons p.seed (p.next ∘ s)

theorem Clock.guarded (p : Clock A) : Guarded p.eqn := by
  intro n s t h
  cases n with
  | zero => rfl
  | succ i => exact congrArg p.next (h i (Nat.lt_succ_self _))

open Examples.JointExecution in
theorem Clock.atTick (p : Clock A) (n : Nat) :
    run (advance p.next) (n+1) (.inr (n,p.seed)) =
      .inl (solve p.eqn p.seed n) := by
  rw [advance_correct]
  congr 1
  induction n with
  | zero => exact (congrFun (solve_fixed p.guarded p.seed) 0).symm
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    exact (congrFun (solve_fixed p.guarded p.seed) (i+1)).symm

open Examples.BranchExecution in
theorem foldBoth (op : Algebra) (t : Tree) :
    run (machine op) (nodes t+1) (.inr (emit t [],[])) = .inl [value op t] ∧
    run (dynamic op) (visits t+1) (.inr ([some t],[])) = .inl [value op t] :=
  ⟨returns op t, dynamic_returns op t⟩

end Forms
