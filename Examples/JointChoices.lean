import Applications.Optimization.Joint
import Examples.ExecutionChoices

/-! Compute n+2 with a primitive for that function. A consumer may want
the raw natural or require a checkpoint also containing n+1. -/
namespace Examples.JointChoices
open _root_.OracleComputation Plan Optimization.Joint Examples.ExecutionChoices

inductive Producer where
  | ask | localAdd | checkpoint
  deriving DecidableEq

inductive Reader where
  | raw | project
  deriving DecidableEq

open Producer Reader

def source : Producer → Code
  | .ask => .query
  | .localAdd => .comp .succ .succ
  | .checkpoint => .pair .query .succ

def expected : Producer → Reader
  | .checkpoint => .project
  | _ => .raw

def finish : Reader → Code → Code
  | .raw, c => c
  | .project, c => .comp .left c

def boundary : Reader → Nat → Nat
  | .raw, n => n+2
  | .project, n => Nat.pair (n+2) (n+1)

theorem producer (p : Producer) (n : Nat) :
    eval twice (source p) n = Part.some (boundary (expected p) n) := by
  cases p <;> simp [source, eval, twice, expected, boundary, Seq.seq]

/-- Retain the whole compatible row. No decoder is applied before joining. -/
abbrev Choice := {z : Producer × Reader // expected z.1 = z.2}

def rows : List Choice :=
  (([ask,localAdd,checkpoint] : List Producer).flatMap fun p =>
    [raw,project].map fun r => (p,r)).filterMap fun z =>
      if h : expected z.1 = z.2 then some ⟨z,h⟩ else none

def remote : Choice := ⟨(ask,raw),rfl⟩
def direct : Choice := ⟨(localAdd,raw),rfl⟩
def saved : Choice := ⟨(checkpoint,project),rfl⟩

theorem enumeration (z : Choice) : z ∈ rows := by
  rcases z with ⟨⟨p,r⟩,h⟩
  cases p <;> cases r <;> first | contradiction | decide +revert

def code (z : Choice) := finish z.val.2 (source z.val.1)

theorem linked (z : Choice) (n : Nat) :
    eval twice (source z.val.1) n = Part.some (boundary z.val.2 n) ∧
    eval twice (code z) n = Part.some (n+2) := by
  have e := (producer z.val.1 n).trans (congrArg (fun r => Part.some (boundary r n)) z.property)
  refine ⟨e,?_⟩
  unfold code
  cases h : z.val.2 <;> rw [h] at e
  · exact e
  · simp [finish,eval,e,boundary]

def callsFor (z : Choice) := if z.val.1 = localAdd then 0 else 1

theorem usage (z : Choice) (n : Nat) : Uses twice (code z) n (n+2) (callsFor z) := by
  rcases z with ⟨⟨p,r⟩,h⟩
  cases p <;> cases r <;> try contradiction
  · exact ⟨_,.query,_,.ask (a := n+2) (Part.mem_some _) (.done _),rfl⟩
  · exact ⟨_,.comp .succ .succ,_,.done _,rfl⟩
  · refine ⟨_,.comp .left (.pair .query .succ),[(n,n+2)],?_,rfl⟩
    apply Runs.ask (o := twice) (n := n) (Part.mem_some (n+2))
    change Runs twice (.done (Nat.pair (n+2) (n+1)).unpair.1) [] (n+2)
    rw [Nat.unpair_pair]
    exact .done _

def size (z : Choice) := (emit (code z)).length
def fee (unitCost : Nat) (z : Choice) := size z + unitCost * callsFor z
def accepts (limit budget : Nat) (pin : Option Reader) (z : Choice) : Bool :=
  size z ≤ limit && callsFor z ≤ budget && (pin.isNone || pin == some z.val.2)

theorem replay {limit budget feeRate fuel : Nat} {pin : Option Reader} {z : Choice}
    (h : search rows (accepts limit budget pin) (fee feeRate) fuel = .found z)
    (n : Nat) :
    eval twice (code z) n = Part.some (n+2) ∧ size z ≤ limit ∧
    (pin = none ∨ pin = some z.val.2) ∧
    (∀ v i, Uses twice (code z) n v i → i ≤ budget) ∧
    (∀ y ∈ rows.take fuel, accepts limit budget pin y = true → fee feeRate z ≤ fee feeRate y) := by
  obtain ⟨_,ha,hmin⟩ := found _ _ _ _ h
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at ha
  have hp : pin = none ∨ pin = some z.val.2 := by simpa using ha.2
  exact ⟨(linked z n).2,ha.1.1,hp,fun _ _ hu => (hu.unique (usage z n)).symm ▸ ha.1.2,hmin⟩

/-- Check against the hand table by cases, independently of the join. -/
theorem table (z : Choice) :
    (z = remote ∧ size z = 1 ∧ callsFor z = 1) ∨
    (z = direct ∧ size z = 3 ∧ callsFor z = 0) ∨
    (z = saved ∧ size z = 5 ∧ callsFor z = 1) := by
  rcases z with ⟨⟨p,r⟩,h⟩
  cases p <;> cases r <;> first | contradiction | decide +revert

theorem pinned_unique (z : Choice) (h : z.val.2 = project) : z = saved := by
  rcases table z with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> first | contradiction | rfl

theorem conflict :
    size remote ≤ 1 ∧ callsFor direct = 0 ∧
    search rows (accepts 1 0 none) (fee 1) 3 = .excluded := by decide

theorem no_witness (z : Choice) : accepts 1 0 none z = false :=
  ((excluded _ _ _ _).mp conflict.2.2).2 z (enumeration z)

theorem trade :
    size remote < size direct ∧ callsFor direct < callsFor remote ∧
    search rows (accepts 5 1 none) (fee 1) 3 = .found remote ∧
    search rows (accepts 5 1 none) (fee 4) 3 = .found direct := by decide

theorem pinned :
    (emit (source ask)).length < (emit (source checkpoint)).length ∧
    callsFor remote = callsFor saved ∧ expected ask ≠ project ∧
    search rows (accepts 5 1 (some project)) (fee 1) 2 = .unknown ∧
    search rows (accepts 5 1 (some project)) (fee 1) 3 = .found saved := by decide

theorem saved_bound (n : Nat) {v i : Nat} (h : Uses twice (code saved) n v i) :
    i ≤ 1 := (replay pinned.2.2.2.2 n).2.2.2.1 v i h

theorem equal_answers (n : Nat) :
    eval twice (code remote) n = eval twice (code saved) n ∧
    eval twice (finish project (source ask)) 0 ≠ Part.some 2 := by
  refine ⟨(linked remote n).2.trans (linked saved n).2.symm,?_⟩
  simp [finish,source,eval,twice]
  rw [show 2 = Nat.pair 1 0 by rfl, Nat.unpair_pair]
  decide

end Examples.JointChoices
