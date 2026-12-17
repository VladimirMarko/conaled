import Applications.OracleComputation.Realization
import Examples.SelectedObservation

/-! First projection of (successor, query). Keep source, evaluator, oracle
realizer and observation independently variable. -/
namespace Examples.ExecutionChoices
open _root_.OracleComputation _root_.OracleComputation.Plan
open SquareKit.RelationTransport

variable {o : Nat →. Nat} {n a : Nat}

theorem skip (o : Nat →. Nat) (n : Nat) : Runs o (demand n) [] (n+1) := .done _

theorem force (h : a ∈ o n) : Runs o (eager n) [(n,a)] (n+1) :=
  .ask h (skip o n)

/-- For a given input, changing strategy loses exactly one possible
distinction on terminating calls. -/
theorem strategy_iff {X : Type} (h : a ∈ o n) (view : Log → Nat → X) :
    Refines o view (demand n) (eager n) ↔ view [] (n+1) = view [(n,a)] (n+1) := by
  unfold Refines
  simp only [(skip o n).observed, (force h).observed]
  exact ⟨fun f => (f _ rfl).symm, fun e _ hx => e.symm.trans hx⟩

theorem parity (h : a ∈ o n) :
    Refines o (fun _ v => v % 2) (demand n) (eager n) :=
  ((strategy_iff h (fun _ v => v)).mpr rfl).map (fun v => v % 2)

theorem answers_agree (h : a ∈ o n) :
    result o (demand n) = result o (eager n) := by
  rw [← Part.eq_some_iff] at h
  simp [eager, result, h]

theorem count_separates (h : a ∈ o n) :
    ¬Refines o (fun t _ => t.length) (demand n) (eager n) := by
  rw [strategy_iff h]
  simp

/-- A completed observation records the actual transcript, even if its
consumer only wants a bound. -/
def Measured (p : Plan) (r : Log × Nat) (o : Nat →. Nat) :=
  Runs o p r.1 r.2

theorem delivery (o : Nat →. Nat) (D : Set Plan) (budget : Nat) :
    (∀ p ∈ D, ∃ t v, Runs o p t v ∧ t.length ≤ budget) ↔
    (∀ p ∈ D, (result o p).Dom) ∧
      image (fun p r => Measured p r o) D ⊆ {r | r.1.length ≤ budget} := by
  rw [image_requirement]
  exact contract o D {r | r.1.length ≤ budget}

theorem no_free_force (h : a ∈ o n) :
    ¬ ({eager n} : Set Plan) ⊆ requirement (fun p r => Measured p r o)
      {r | r.1.length ≤ 0} := by
  intro free
  have bad : [(n,a)].length ≤ 0 := free (Set.mem_singleton _) ([(n,a)],n+1) (force h)
  exact Nat.not_succ_le_zero 0 bad

theorem empty_safe (h : ¬(o n).Dom) :
    eager n ∈ requirement (fun p r => Measured p r o) ∅ ∧ ¬(result o (eager n)).Dom := by
  have stuck : ¬(result o (eager n)).Dom := fun d => h d.1
  refine ⟨fun r hr => ?_, stuck⟩
  exact (stuck (Part.dom_iff_mem.mpr ⟨r.2, (adequate o _ _).mpr ⟨r.1,hr⟩⟩)).elim

theorem divergent (o : Nat →. Nat) (n : Nat) :
    let missing := eval o OracleComputation.diverge
    (result missing (demand n)).Dom ∧ ¬(result missing (eager n)).Dom :=
  ⟨trivial, (empty_safe (OracleComputation.diverge_never o n)).2⟩

/-- Total with a relative query, no uniform ordinary provider. Yet this
first projection already has ordinary code and needs no implementation of H. -/
theorem unavailable :
    (∀ n, (eval haltingOracle (eagerCode haltingOracle).val n).Dom) ∧
    (∀ q : Nat.Partrec.Code, q.eval ≠ haltingOracle) ∧
    (∀ n, SelectedObservation.firstCode.eval n = result haltingOracle (demand n)) := by
  refine ⟨fun n => ?_, OracleComputation.no_ordinary_halting_realizer,
    SelectedObservation.first_code_meaning haltingAnswer⟩
  rw [(eagerCode haltingOracle).property]
  exact terminates haltingOracle_total _

/-- Even over all plans an audit requiring a recorded call and a zero-call
budget are separately achievable but incompatible on a common strategy. -/
theorem incompatible (h : a ∈ o n) :
    (∃ p, Runs o p [(n,a)] (n+1)) ∧
    (∃ p, Runs o p [] (n+1)) ∧
    ¬∃ p, Runs o p [(n,a)] (n+1) ∧ Runs o p [] (n+1) := by
  refine ⟨⟨_,force h⟩,⟨_,skip o n⟩,?_⟩
  rintro ⟨_,g,j⟩
  cases (g.unique j).1

/-! One logical query, two successor queries, then no external calls. -/

abbrev inc (n : Nat) : Part Nat := .some (n+1)
abbrev twice (n : Nat) : Part Nat := .some (n+2)
abbrev ground := Nat.Partrec.Code.zero.eval

def split : Change twice inc :=
  ⟨.comp .query .query, by funext n; simp [eval, inc]⟩

def supply : Change inc ground := ⟨.succ,rfl⟩

def middle (n : Nat) : Plan := .ask n fun i => .ask i fun _ => demand n

/-- Associate the plans with the *syntax* of the three realizers. -/
theorem initial_plan : Expands (eagerCode twice).val eager := by
  simpa [Plan.thenDo, demand, eager] using!
    Expands.comp .left (.pair .succ .query)

theorem intermediate_plan :
    Expands (realize split (eagerCode twice)).val middle := by
  simpa [Plan.thenDo, demand, middle] using!
    Expands.comp .left (.pair .succ (.comp .query .query))

theorem final_plan :
    Expands (realize (split.thenDo supply) (eagerCode twice)).val demand := by
  simpa [Plan.thenDo, demand] using!
    Expands.comp .left (.pair .succ (.comp .succ .succ))

theorem middle_run (n : Nat) :
    Runs inc (middle n) [(n,n+1),(n+1,n+2)] (n+1) :=
  .ask (Part.mem_some _) (.ask (Part.mem_some _) (skip inc n))

theorem middle_code (n : Nat) :
    eval inc (realize split (eagerCode twice)).val n = result inc (middle n) :=
  (intermediate_plan.adequate inc n).symm

theorem two_changes :
    substitute supply.val (realize split (eagerCode twice)).val =
      (realize (split.thenDo supply) (eagerCode twice)).val :=
  realize_comp split supply _

theorem discharged (n : Nat) :
    let c := ordinary (split.thenDo supply) (eagerCode twice) .zero rfl
    c.val.eval n = result ground (demand n) := by
  dsimp only
  rw [(ordinary (split.thenDo supply) (eagerCode twice) .zero rfl).property]
  simp [result, eager, twice, demand]

/-- Same partial result through two model changes. Cost belongs to the
chosen execution semantics for the code *at that stage*. -/
def Uses (o : Nat →. Nat) (c : Code) (n v count : Nat) :=
  ∃ p, Expands c p ∧ ∃ t, Runs o (p n) t v ∧ t.length = count

theorem Uses.unique {c : Code} {v w i j : Nat}
    (h : Uses o c n v i) (g : Uses o c n w j) : i = j := by
  obtain ⟨p,hp,t,ht,rfl⟩ := h
  obtain ⟨q,hq,u,hu,rfl⟩ := g
  cases hp.unique hq
  exact congrArg List.length (ht.unique hu).1

theorem calls (n : Nat) :
    Uses twice (eagerCode twice).val n (n+1) 1 ∧
    Uses inc (realize split (eagerCode twice)).val n (n+1) 2 ∧
    Uses ground (realize (split.thenDo supply) (eagerCode twice)).val n (n+1) 0 :=
  ⟨⟨_,initial_plan,_,force (Part.mem_some (n+2)),rfl⟩,
   ⟨_,intermediate_plan,_,middle_run n,rfl⟩,⟨_,final_plan,_,skip ground n,rfl⟩⟩

theorem not_preserved (n : Nat) :
    ¬Uses inc (realize split (eagerCode twice)).val n (n+1) 1 :=
  fun h => absurd (h.unique (calls n).2.1) (by decide)

/-! A client of the evidence calculus. The fee limit is data. Keep the
actual trace through the last leg even when the public result forgets it. -/

abbrev Receipt (o : Nat →. Nat) (p : Plan) (r : Log × Nat) :=
  PLift (Measured p r o)

abbrev Erase (r : Log × Nat) (v : Nat) := PLift (r.2 = v)

abbrev Grant (o : Nat →. Nat) (p : Plan) :=
  { limit : Nat // ∀ t v, Runs o p t v → t.length ≤ limit }

abbrev Bill (_ : Nat) := { costs : Nat × Nat // costs.1 ≤ costs.2 }

def invoice (o : Nat →. Nat) (v : Nat)
    (h : Arrival Erase (Arrival (Receipt o) (Grant o)) v) : Bill v :=
  match h with
  | ⟨⟨t,w⟩,_,_,run,g⟩ => ⟨(t.length,g.val),g.property t w run.down⟩

def collect (o : Nat →. Nat) (p : Plan) (g : Grant o p) :
    Demand (Receipt o) (Demand Erase Bill) p :=
  transpose (Receipt o) (Grant o) (Demand Erase Bill)
    (transpose Erase (Arrival (Receipt o) (Grant o)) Bill (invoice o)) p g

theorem bill_via (p : Plan) (g : Grant o p) :
    demandVia (Receipt o) Erase Bill p (transpose (Via (Receipt o) Erase) (Grant o) Bill
      (fun v h => invoice o v (arriveVia (Receipt o) Erase (Grant o) v h)) p g) =
      collect o p g :=
  transpose_via _ _ _ _ _ _ _

def exactGrant {p : Plan} {t : Log} {v : Nat} (h : Runs o p t v) : Grant o p :=
  ⟨t.length, fun _ _ ht => Nat.le_of_eq (congrArg List.length (ht.unique h).1)⟩

theorem different_bills (h : a ∈ o n) :
    (collect o _ (exactGrant (skip o n)) ([],n+1) ⟨skip o n⟩ (n+1) ⟨rfl⟩).val = (0,0) ∧
    (collect o _ (exactGrant (force h)) ([(n,a)],n+1) ⟨force h⟩ (n+1) ⟨rfl⟩).val =
      (1,1) := ⟨rfl,rfl⟩

end Examples.ExecutionChoices
