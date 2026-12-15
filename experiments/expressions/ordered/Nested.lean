import Query
namespace Ordered
open StackMachine.Wiring Applications.Parallel.PrefixDAG SuppliedLaw ScopedFamily

private theorem chosen_eq : chosen = nested (.input false) 6 := rfl

theorem lower (w : Network n) (p : Port n)
    (h : p.run (fun _ => 1) 0 (w.run (fun _ => 1) 0 Nat.add) =
      plan.value Nat.add 1 1) : 63 ≤ n := by
  have eq : plan = ⟨nested (.input false) 6, action⟩ :=
    congrArg (ScopedFamily.Plan.mk chosen) ((IterationCost.quote_count AuthorText.user_steps).trans rfl)
  rw [eq] at h
  have le := required 6 w p h
  change 64 ≤ n + 1 at le
  omega

#eval built.1.plan.count
