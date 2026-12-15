import Iteration
import LawClient
import UseTable
open NamedTrial ScopedFamily AuthorText SuppliedLaw IterationCost

theorem recipe_matches : plan.action = recipe :=
  (quote_count user_steps).trans rfl

theorem exact_sample :
    (SelectedRows.user_example.result : Nat) = plan.value Nat.add 1 3 := by
  change _ = Tree.read plan.action Nat.add inputs chosen
  rw [recipe_matches]
  exact SelectedRows.user_example.sound inputs rfl

#eval show Nat from SelectedRows.user_example.result

open SquareKit.Author
theorem size_value (p : Plan) (x y : Word) (hx : x.length = 1) (hy : y.length = 3) :
    (p.value List.append x y).length = p.value Nat.add 1 3 := by
  exact Tree.related (fun (w : Word) n => w.length = n) List.append Nat.add
    (fun h k => List.length_append.trans (congrArg₂ Nat.add h k))
    p.action p.program (fun (i : Bool) => if i then y else x) inputs (by
      intro i
      change Bool at i
      cases i
      · exact hx
      · exact hy)

theorem transfer_size {Z : Type} (p : Plan) (v : Word × Z) (z : Z) (n : Nat)
    (x y : Word) (e : v = (p.value List.append x y,z)) (k : n = p.value Nat.add 1 3)
    (hx : x.length = 1) (hy : y.length = 3) : (v.1.length,v.2) = (n,z) := by
  rw [e,k]
  exact congrArg (fun i => (i,z)) (size_value p x y hx hy)

theorem observed (s : Tail) (z : StackOf s) (x y : Word) (hx : x.length = 1) (hy : y.length = 3) :
    ((user_run user_example s x y z).1.length, (user_run user_example s x y z).2) =
      ((SelectedRows.user_example.result : Nat),z) := by
  exact transfer_size plan (user_run user_example s x y z) z _ x y
    (SuppliedLaw.execution s x y z) exact_sample hx hy

/-- Conditional on agreement of the snapshots and the selected row check.
The installed proof independently connects this build to execution. -/
theorem admitted {base bytes rows} {live : Lean.Environment}
    (h : checkWith NamedRows.select base live.find? bytes = .ok rows)
    (seen : NamedRows.verify live rows = .ok ()) :
    ∃ es, AuthorSource.readFile bytes = some es ∧ AuthorSource.Corresponds base live.find? [] es ∧
      NamedRows.select es = .ok rows ∧ NamedRows.verify live rows = .ok () ∧
      user_example = Installed.encode chosen ∧ user_lower user_example = plan.code ∧
      ∀ (s : Tail) (x y : Word) (z : StackOf s),
        user_run user_example s x y z = (plan.value List.append x y, z) := by
  obtain ⟨es, src, agree, found⟩ := checkWith_sound h
  exact ⟨es, src, agree, found, seen, installed.program, Installed.lowering installed, execution⟩

/-- A second invocation at the same depth can have a different current slot. -/
theorem changed_slot :
    runAt SelectedRows.user_inner.result (extend inputs 4) = 5 ∧
    runAt SelectedRows.user_inner.result (extend inputs 20) = 21 := by
  exact ⟨rfl,rfl⟩
