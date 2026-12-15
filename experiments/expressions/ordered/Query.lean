import Iteration
import LawClient
import OrderedRows
namespace Ordered
open ScopedFamily StackMachine.Wiring AuthorText SuppliedLaw SquareKit.Author

def ports : Slot 0 → Ref := fun (b : Bool) => .inl (if b then 1 else 0)

def network (j : Job 0) := j ports {}

def built := network SelectedRows.user_example.job

theorem compile_sound {e : user_Term} (l : NamedTrial.Link 0 e) {book : Book} (a : l.needs book)
    {A : Type} (op : A → A → A) (x y z : A) :
    Holds (fun j => if j = 0 then x else y) z op (network l.job).1.plan (network l.job).2
      (ScopedFamily.Plan.value ⟨l.tree,action⟩ op x y) := by
  let f := fun j : Nat => if j = 0 then x else y
  let v := fun i : Bool => if i then y else x
  have env : ∀ i, Holds f z op start (ports i) (v i) := by
    intro i
    change Bool at i
    cases i <;> exact ⟨(fun _ h => by cases h),rfl⟩
  exact (l.sound a f z op {} ports v (fun _ m => by cases m) env).2.2

theorem denotes {A : Type} (op : A → A → A) (x y z : A) :
    Holds (fun j => if j = 0 then x else y) z op built.1.plan built.2 (plan.value op x y) := by
  have e : plan.action = action := (IterationCost.quote_count user_steps).trans rfl
  have eq : plan = ⟨chosen, action⟩ := congrArg (ScopedFamily.Plan.mk chosen) e
  rw [eq]
  have result := compile_sound (book := catalogue) SelectedRows.user_example RowProofs.SelectedRows.user_example op x y z
  unfold built chosen
  exact result

variable {A M : Type} [Monoid M] (μ : A → M) (x y : List A)

def view := prepare μ built.1.plan built.2 x y

theorem valid : View.Valid μ (view μ x y) (plan.value List.append x y) :=
  prepared_of_value μ x y _ _ _ (denotes List.append x y []).2

theorem observe {u : List A} {v : View A M} {μ : A → M}
    (h : v.Valid μ u) (i : Nat) : (v.get i).1 = u[i]? ∧ (v.get i).2 ≤ v.n :=
  ⟨(h.get_eq i).1, Nat.le_trans (h.get_eq i).2 (le_of_eq h.2.2)⟩

theorem transfer {Z : Type} {u : List A} {v : View A M} {μ : A → M}
    {z : Z} {pair : List A × Z} (e : pair = (u,z)) (h : v.Valid μ u) (i : Nat) :
    (v.get i).1 = pair.1[i]? ∧ pair.2 = z ∧ (v.get i).2 ≤ v.n := by
  rw [e]
  exact ⟨(observe h i).1,rfl,(observe h i).2⟩

theorem plan_query (s : Tail) (z : StackMachine.Stack (List A) s) (i : Nat) :
    let result := binaryRun (List A) List.append s plan.code x y z
    ((view μ x y).get i).1 = result.1[i]? ∧ result.2 = z ∧
      ((view μ x y).get i).2 ≤ (view μ x y).n :=
  transfer (plan.executes List.append s x y z) (valid μ x y) i

theorem query (μ : Letter → M) (s : Tail) (a b : Word) (z : StackOf s) (i : Nat) :
    ((view μ a b).get i).1 = (user_run user_example s a b z).1[i]? ∧
      (user_run user_example s a b z).2 = z ∧ ((view μ a b).get i).2 ≤ (view μ a b).n :=
  transfer (SuppliedLaw.execution s a b z) (valid μ a b) i

#eval (built.1.plan.count, built.1.entries.length, built.1.hits, built.1.scans, built.1.cells, built.1.captured)

/-- Conditional on the two snapshot checks. The run and lookup statements
are independent of the byte reader and use this installed root. -/
theorem admission {base bytes rows} {live : Lean.Environment}
    (h : checkWith NamedRows.select base live.find? bytes = .ok rows)
    (seen : OrderedRows.verify live rows = .ok ()) :
    ∃ es, AuthorSource.readFile bytes = some es ∧ AuthorSource.Corresponds base live.find? [] es ∧
      NamedRows.select es = .ok rows ∧ OrderedRows.verify live rows = .ok () ∧
      user_example = Installed.encode chosen ∧ user_lower user_example = plan.code ∧
      ∀ (s : Tail) (a b : Word) (z : StackOf s) (i : Nat),
        ((view (fun _ => (1 : Nat)) a b).get i).1 = (user_run user_example s a b z).1[i]? ∧
          (user_run user_example s a b z).2 = z := by
  obtain ⟨es, src, agree, found⟩ := checkWith_sound h
  refine ⟨es, src, agree, found, seen, installed.program, Installed.lowering installed, ?_⟩
  intro s a b z i
  have hq := query (fun _ => (1 : Nat)) s a b z i
  exact ⟨hq.1,hq.2.1⟩
