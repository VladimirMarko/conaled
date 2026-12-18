import A
import B
import C
import D

/-! Post-trial comparisons. None of these proofs were available to the authors. -/
namespace Comparison
open PartialLoop Examples.BranchExecution Examples.JointExecution

private theorem same_run {S : Type} (p q : Body S Nat S)
    (h : ∀ x, denote p x = denote q x) (n : Nat) (x : S) :
    run p n (.inr x) = run q n (.inr x) := by
  simpa using transport q p id (by intro s; simp [h]) n x

theorem plain (p : Bool) (inc : Nat → Nat) (n : Nat) (s : Nat × Nat) :
    run (A.meter p inc) n (.inr s) = run (B.meter p inc).body n (.inr s) := by
  apply same_run
  rintro ⟨_|k,c⟩ <;> cases p <;> rfl

/-- Compare full residuals, even the counter hidden in the erasure test. -/
theorem instrumented (p : Bool) (inc : Nat → Nat) (n : Nat) (s : (Nat × Nat) × Nat) :
    run (A.audit (A.meter p inc)) n (.inr s) = run (B.audit p inc).body n (.inr s) := by
  apply same_run
  rintro ⟨⟨_|k,c⟩,a⟩ <;> cases p <;> rfl

theorem clocks (n : Nat) :
    run (advance C.step) (n+1) (.inr (n,2,5)) =
      run (advance D.coupled.next) (n+1) (.inr (n,2,5)) ∧
    run (advance C.exchanged) (n+1) (.inr (n,5,2)) =
      run (advance D.exchanged.next) (n+1) (.inr (n,5,2)) := by
  rw [(C.both n).1, (C.both n).2, (D.deliveries n).1, (D.deliveries n).2]
  exact ⟨rfl,rfl⟩

theorem branches (op : Algebra) (t : Tree) :
    run (machine (C.reversed op)) (nodes (C.mirror t)+1)
      (.inr (emit (C.mirror t) [],[])) =
    run (machine (D.reversed op)) (nodes (D.mirror t)+1)
      (.inr (emit (D.mirror t) [],[])) ∧
    run (dynamic (C.reversed op)) (visits (C.mirror t)+1)
      (.inr ([some (C.mirror t)],[])) =
    run (dynamic (D.reversed op)) (visits (D.mirror t)+1)
      (.inr ([some (D.mirror t)],[])) :=
  ⟨(C.execute op t).1.trans (D.executions op t).1.symm,
   (C.execute op t).2.trans (D.executions op t).2.symm⟩

end Comparison
