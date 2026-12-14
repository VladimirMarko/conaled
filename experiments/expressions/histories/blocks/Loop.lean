import Work

/-! Two execution strategies for one stored body. No function is stored in the code.
The evaluator supplies k by a recursive call on the proper body subprogram. -/
namespace HistoryBlocks
open Branches HistoryCost

structure Bill where
  steps : Nat := 0
  work : Work := {}
  deriving Repr, DecidableEq

def Bill.plus (a b : Bill) : Bill := ⟨a.steps + b.steps, a.work.plus b.work⟩

abbrev Answer := Runs × Bill

def chargeCall (b : Bill) : Bill := (Bill.mk 0 {invokes := 1}).plus b

def prepend (xs : List Bool) (ys : Runs) (rest : Runs) : Runs :=
  ys.foldr (fun y acc => (xs ++ y.1, y.2) :: acc) rest

theorem prepend_eq (xs : List Bool) (ys rest : Runs) :
    prepend xs ys rest = ys.map (fun y => (xs ++ y.1, y.2)) ++ rest := by
  induction ys <;> simp_all [prepend]

/-- Call the body once per successful prefix entry. -/
def each (k : Bool → Answer) : Runs → Answer
  | [] => ([],{})
  | (xs, b) :: ps =>
    let y := k b
    let t := each k ps
    let w := y.1.length
    let merge : Bill := ⟨0,{scans := 1, pairs := w, copied := w * xs.length}⟩
    (prepend xs y.1 t.1, merge.plus (y.2.plus t.2))

theorem each_eq (k : Bool → Answer) (ps : Runs) :
    (each k ps).1 = joinRuns ps (fun b => (k b).1) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨xs, b⟩
    rw [each]
    simp only [prepend_eq, ih, joinRuns, List.flatMap_cons]

structure Seen where
  low : Bool := false
  high : Bool := false
  visits : Nat := 0

def find : Runs → Seen
  | [] => {}
  | p :: ps =>
    let s := find ps
    ⟨!p.2 || s.low, p.2 || s.high, 1+s.visits⟩

def needed (s : Seen) (b : Bool) := if b then s.high else s.low

theorem seen_iff (ps : Runs) (b : Bool) :
    needed (find ps) b = true ↔ ∃ p ∈ ps, p.2 = b := by
  induction ps with
  | nil => cases b <;> simp [needed, find]
  | cons p ps ih =>
    cases b <;> cases e : p.2 <;>
      simp [needed, find, List.mem_cons, or_and_right, exists_or, e] at ih ⊢ <;> exact ih

theorem visits (ps : Runs) : (find ps).visits = ps.length := by
  induction ps with
  | nil => rfl
  | cons _ _ ih => simp [find, ih, Nat.add_comm]

def once (s : Seen) (k : Bool → Answer) (b : Bool) : Answer :=
  if needed s b then k b else ([],{})

/-- At most two calls here. Then traverse the original list in its original order. -/
def cache (k : Bool → Answer) (ps : Runs) : Answer :=
  let s := find ps
  let l := once s k false
  let r := once s k true
  let t := each (fun b => if b then (r.1,{}) else (l.1,{})) ps
  let pre : Bill := ⟨0,{scans := s.visits}⟩
  (t.1, pre.plus ((l.2.plus r.2).plus t.2))

theorem once_eq (ps : Runs) (k : Bool → Answer) (p) (h : p ∈ ps) :
    (once (find ps) k p.2).1 = (k p.2).1 := by
  have e := (seen_iff ps p.2).mpr ⟨p, h, rfl⟩
  simp [once, e]

theorem cache_eq (k : Bool → Answer) (ps : Runs) :
    (cache k ps).1 = joinRuns ps (fun b => (k b).1) := by
  simp only [cache, each_eq, joinRuns]
  apply List.flatMap_congr
  intro p h
  have e := once_eq ps k p h
  cases g : p.2 <;> simp [g] at e ⊢ <;> rw [e]

end HistoryBlocks
