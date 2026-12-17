import Applications.OracleComputation.Compilation
import Applications.OracleComputation.Strategy

/-! Model maps carry actual relative code. Substitution preserves partial
results. It need not preserve the number of calls to the target oracle. -/
namespace OracleComputation

abbrev Change (o p : Nat →. Nat) := { q : Code // eval p q = o }

namespace Change
variable {o p r s : Nat →. Nat}

def refl (o : Nat →. Nat) : Change o o := ⟨.query,rfl⟩

def thenDo (a : Change o p) (b : Change p r) : Change o r :=
  ⟨substitute b.val a.val, (substitute_realizes b.property _).trans a.property⟩

theorem refl_thenDo (a : Change o p) : (refl o).thenDo a = a := rfl

theorem substitute_query (c : Code) : substitute .query c = c := by
  induction c <;> simp_all [substitute]

theorem thenDo_refl (a : Change o p) : a.thenDo (refl p) = a :=
  Subtype.ext (substitute_query _)

theorem thenDo_assoc (a : Change o p) (b : Change p r) (c : Change r s) :
    (a.thenDo b).thenDo c = a.thenDo (b.thenDo c) :=
  Subtype.ext (substitute_comp c.val b.val a.val)

end Change

/-- A supplied implementation for a strategy's result, with no promise
about the trace of the implementing code. -/
abbrev Implements (o : Nat →. Nat) (strategy : Nat → Plan) :=
  { c : Code // eval o c = fun n => Plan.result o (strategy n) }

/-- Keep the source strategy fixed, including its original oracle. -/
def realize {o p : Nat →. Nat} {strategy : Nat → Plan}
    (a : Change o p) (c : Implements o strategy) :
    { d : Code // eval p d = fun n => Plan.result o (strategy n) } :=
  ⟨substitute a.val c.val, (substitute_realizes a.property _).trans c.property⟩

theorem realize_comp {o p r : Nat →. Nat} {strategy : Nat → Plan}
    (a : Change o p) (b : Change p r) (c : Implements o strategy) :
    substitute b.val (realize a c).val = (realize (a.thenDo b) c).val :=
  substitute_comp _ _ _

/-- Demand only the first component of (successor, query). -/
def demand (n : Nat) : Plan := .done (n + 1)

/-- Evaluate the pair before projecting. -/
def eager (n : Nat) : Plan := .ask n fun _ => demand n

def demandCode (o : Nat →. Nat) : Implements o demand := ⟨.succ,rfl⟩

def eagerCode (o : Nat →. Nat) : Implements o eager :=
  ⟨.comp .left (.pair .succ .query), by
    funext n
    simp [eval, Seq.seq, Part.bind_some, Plan.result, eager, demand]⟩

/-- Ordinary discharge requires code implementing the target primitive. -/
def ordinary {o p : Nat →. Nat} {strategy : Nat → Plan}
    (a : Change o p) (c : Implements o strategy)
    (q : Nat.Partrec.Code) (h : q.eval = p) :
    { d : Nat.Partrec.Code // d.eval = fun n => Plan.result o (strategy n) } :=
  ⟨toOrdinary q (realize a c).val, by
    rw [toOrdinary_correct, h]
    exact (realize a c).property⟩

/-- Sequence the actual requests in a strategy. -/
def Plan.thenDo (p : Plan) (k : Nat → Plan) : Plan :=
  match p with
  | .done n => k n
  | .ask i f => .ask i fun a => (f a).thenDo k

theorem Plan.result_thenDo (o : Nat →. Nat) (p : Plan) (k : Nat → Plan) :
    Plan.result o (p.thenDo k) = (Plan.result o p).bind (fun n => Plan.result o (k n)) := by
  induction p with
  | done => simp [thenDo, result]
  | ask i f ih => simp [thenDo, result, ih, Part.bind_assoc]

/-- A left-to-right interpretation of the straight-line code used below.
Only query counts as an external call. Recursion and search have no rule. -/
inductive Expands : Code → (Nat → Plan) → Prop
  | succ : Expands .succ demand
  | left : Expands .left (fun n => .done n.unpair.1)
  | query : Expands .query (fun n => .ask n .done)
  | comp {f g p q} : Expands f p → Expands g q →
      Expands (.comp f g) (fun n => (q n).thenDo p)
  | pair {f g p q} : Expands f p → Expands g q →
      Expands (.pair f g) (fun n => (p n).thenDo fun a =>
        (q n).thenDo fun b => .done (Nat.pair a b))

theorem Expands.adequate {c : Code} {p : Nat → Plan} (h : Expands c p)
    (o : Nat →. Nat) (n : Nat) : Plan.result o (p n) = eval o c n := by
  induction h generalizing n with
  | succ | left => rfl
  | query => exact Part.bind_some_right _
  | comp _ _ hf hg =>
    simp only [Plan.result_thenDo, hf, hg, eval]
    rfl
  | pair _ _ hf hg =>
    simp only [Plan.result_thenDo, hf, hg, Plan.result, eval]
    simp [Seq.seq, Part.map_eq_map, Part.bind_map, Part.bind_some_eq_map]

theorem Expands.unique {c : Code} {p q : Nat → Plan}
    (h : Expands c p) (g : Expands c q) : p = q := by
  induction h generalizing q with
  | comp _ _ hf hg | pair _ _ hf hg =>
    cases g
    rename_i _ _ f g
    rw [hf f, hg g]
  | _ => cases g; rfl

end OracleComputation
