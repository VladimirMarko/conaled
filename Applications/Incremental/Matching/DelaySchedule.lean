import Applications.Incremental.Matching.DelayPrice

/-! Project arbitrary batches to accepted changes. Compare realized schedules with online decisions. -/
namespace Incremental.Matching.Delay
open Dijkstra.Store VectorSum
variable {n : Nat}

def width (y : World n) (p : Batch n) :=
  let q := (group (blank n) p).2
  if check y.val q then q.length else 0

def widths : World n → List (Batch n) → List Nat
  | _,[] => []
  | y,p::ps =>
    let k := width y p
    let ks := widths (submit y p) ps
    if k = 0 then ks else k::ks

theorem positive_widths (y : World n) (ps : List (Batch n)) :
    ∀ k ∈ widths y ps, 0 < k := by
  induction ps generalizing y with
  | nil => simp [widths]
  | cons p ps ih =>
    rw [widths]
    split
    · exact ih _
    · simp only [List.forall_mem_cons]
      exact ⟨by omega,ih _⟩

def charge (d : Device n) (p : Batch n) (m : Move) :=
  let q := (group d.scratch p).2
  if check (fun i => (lookup d.index.rows i).1) q && !q.isEmpty then
    price n q.length d.live m
  else 0

theorem active_step {y : World n} {d : Device n} (h : Correct y d) (p : Batch n) (m : Move) :
    let z := fire (lower cross) (fun _ _ => m) d p
    (z.1.live,charge d p m) =
      if width y p = 0 then (d.live,0) else (m.active,price n (width y p) d.live m) := by
  have b : d.scratch = blank n := by
    apply Vector.ext
    intro i hi
    exact (h.2.1 ⟨i,hi⟩).trans (clear_blank n ⟨i,hi⟩).symm
  have read : (fun i => (lookup d.index.rows i).1) = y.val := funext h.1.1.1
  simp only [fire,charge,width,update,read,b]
  by_cases ok : check y.val (group (blank n) p).2 = true
  · simp [ok]
    split <;> simp_all
  · simp [ok]

def expand : World n → List (Batch n) → List (Nat × Move) → List (Move × Batch n)
  | _,[],_ => []
  | y,p::ps,ms =>
    if width y p = 0 then (.scan,p)::expand (submit y p) ps ms
    else ((ms.headD (0,.scan)).2,p)::expand (submit y p) ps ms.tail

def paid (demand : Bool) : Device n → List (Move × Batch n) → Nat
  | d,[] => finish n demand d.live
  | d,(m,p)::ps => charge d p m + paid demand (fire (lower cross) (fun _ _ => m) d p).1 ps

theorem realized (demand : Bool) {y : World n} {d : Device n} (h : Correct y d)
    (ps : List (Batch n)) (ms : List (Nat × Move)) (e : ms.map Prod.fst = widths y ps) :
    paid demand d (expand y ps ms) = expense n demand d.live ms := by
  induction ps generalizing d y ms with
  | nil =>
    simp [widths] at e
    subst ms
    rfl
  | cons p ps ih =>
    rw [widths] at e
    rw [expand]
    split
    · rename_i he
      simp only [he,ite_true] at e
      have a := active_step h p .scan
      simp only [he,ite_true,Prod.mk.injEq] at a
      rw [paid,ih (fire_ok h _ p).1 ms e,a.1,a.2,zero_add]
    · rename_i he
      simp only [he,ite_false] at e
      cases ms with
      | nil => contradiction
      | cons m ms =>
        rcases m with ⟨k,m⟩
        simp only [List.map_cons,List.cons.injEq] at e
        have a := active_step h p m
        simp only [he,ite_false,Prod.mk.injEq] at a
        simp only [List.headD_cons,List.tail_cons]
        rw [paid,ih (fire_ok h _ p).1 ms e.2,a.1,a.2,expense,e.1]

def deliver (e : Expr) (d : Device n) : Device n :=
  if d.live then d else
    {d with index := ⟨restoreRows e d.index.rows,d.index.total⟩, live := true}

theorem delivered {y : World n} {d : Device n} (h : Correct y d) :
    let z := deliver (lower cross) d
    Correct y z ∧ Valid cross warmRule y.val z.index := by
  simp only [deliver]
  split
  · rename_i hw
    exact ⟨h,h.1.2 hw⟩
  · have v : Safe y.val true (renewAll (lower cross) d.index []) := renew_ok h.1.1 []
    have ready : Valid cross warmRule y.val
        ⟨restoreRows (lower cross) d.index.rows,d.index.total⟩ :=
      ⟨(v.2 rfl).1,h.1.1.2⟩
    exact ⟨⟨warm ready,h.2⟩,ready⟩

theorem least_paid (extra demand : Bool) {y : World n} {d : Device n} (h : Correct y d)
    (ps : List (Batch n)) :
    IsLeast {z | ∃ ms, Schedule extra (widths y ps) ms ∧
      paid demand d (expand y ps ms) = z}
      ((optimum n extra demand (widths y ps)).get d.live) := by
  obtain ⟨⟨ms,sch,eq⟩,le⟩ := optimal n extra demand d.live (widths y ps)
  constructor
  · exact ⟨ms,sch,(realized demand h ps ms sch.1).trans eq⟩
  · rintro _ ⟨ms,ok,rfl⟩
    exact le ⟨ms,ok,(realized demand h ps ms ok.1).symm⟩

def choose (extra : Bool) (n : Nat) (live : Bool) (k : Nat) : Move :=
  if extra then dropTrace n k true
  else if live && decide (10*k ≤ 3*n+1) then .keep else .scan

theorem choose_le (w : Bool) (k : Nat) (pos : 0 < k) {m : Move} {extra : Bool}
    (ok : Allowed extra m) : price n k w (choose extra n w k) ≤ price n k w m := by
  cases extra
  · by_cases h : 10*k ≤ 3*n+1 <;> cases m <;> cases w <;>
      simp [choose,h,price,Move.active,Allowed] at ok ⊢ <;> omega
  · change price n k w (dropTrace n k true) ≤ _
    rw [cold_price]
    cases m <;> cases w <;> simp [price,Move.active] <;> omega

def chooseBatch (extra : Bool) : Pick n := fun w q => choose extra n w q.length

theorem choose_ok (extra w : Bool) (n k : Nat) :
    Allowed extra (choose extra n w k) := by
  unfold choose
  split
  · simp_all [Allowed]
  · split <;> simp [Allowed]

theorem sparse_loss (r : Nat) :
    let ps := List.replicate (r+1) (1,choose false 64 false 1)
    expense 64 false false ps = 192*(r+1) ∧
    (optimum 64 false false (List.replicate (r+1) 1)).cold ≤ 769+10*r :=
  greedy_loss r

def bounded (limit : Nat) : Pick n :=
  fun _ q => if byDrop limit q then .compact else .scan

theorem bounded_eq (n : Nat) :
    bounded (n := n) (3*n/4) = chooseBatch true := by
  funext w q
  simp [bounded,byDrop,chooseBatch,choose,dropTrace]
  split_ifs <;> first | rfl | omega

def onlinePaid (demand : Bool) (policy : Pick n) : Device n → List (Batch n) → Nat
  | d,[] => finish n demand d.live
  | d,p::ps =>
    let q := (group d.scratch p).2
    charge d p (policy d.live q) +
      onlinePaid demand policy (fire (lower cross) policy d p).1 ps

theorem fire_local (e : Expr) (d : Device n) (p : Batch n) (f : Pick n) :
    fire e f d p = fire e (fun _ _ => f d.live (group d.scratch p).2) d p := rfl

/-- A width-only choice pays the schedule price on its accepted, nonempty batches.
The policy's own decision work is accounted for separately. -/
theorem online_expense {y : World n} {d : Device n} (h : Correct y d) (ps : List (Batch n))
    (demand : Bool) (pick : Nat → Move) :
    onlinePaid demand (fun _ q => pick q.length) d ps =
      expense n demand d.live ((widths y ps).map fun k => (k,pick k)) := by
  induction ps generalizing d y with
  | nil => rfl
  | cons p ps ih =>
    let q := (group d.scratch p).2
    let m := pick q.length
    have step := active_step h p m
    rw [onlinePaid,ih (fire_ok h _ p).1,fire_local,widths]
    by_cases zero : width y p = 0
    · simp only [zero,ite_true,Prod.mk.injEq] at step
      simp only [zero,ite_true]
      rw [step.1,step.2,zero_add]
    · have eq : width y p = q.length := by
        have b : d.scratch = blank n := by
          apply Vector.ext
          intro i hi
          exact (h.2.1 ⟨i,hi⟩).trans (clear_blank n ⟨i,hi⟩).symm
        simp only [width,q,b] at *
        split <;> simp_all
      simp only [zero,ite_false,Prod.mk.injEq] at step
      simp only [zero,ite_false]
      rw [step.1,step.2]
      rw [List.map_cons,expense,eq]

theorem online_least {y : World n} {d : Device n} (h : Correct y d) (ps : List (Batch n)) :
    onlinePaid false (chooseBatch true) d ps =
      (optimum n true false (widths y ps)).get d.live :=
  (online_expense h ps false (fun k => dropTrace n k true)).trans
    (online_min n d.live (positive_widths y ps))

theorem optimal_bounded {y : World n} {d : Device n} (h : Correct y d) (ps : List (Batch n)) :
    IsLeast {z | ∃ ms, Schedule true (widths y ps) ms ∧ paid false d (expand y ps ms) = z}
      (onlinePaid false (bounded (3*n/4)) d ps) := by
  rw [bounded_eq,online_least h]
  exact least_paid true false h ps

def decision (n k : Nat) := 2*min k (3*n/4) + 3

theorem bounded_loss {k : Nat} (le : k ≤ n) (w : Bool) :
    price n k w .compact < price n k w (dropTrace n k true) + decision n k := by
  rw [cold_price]
  cases w <;> simp [price,Move.active,decision] <;> omega

theorem compact_le (n : Nat) (ks : List Nat) (ok : ∀ k ∈ ks, k ≤ n)
    (demand w : Bool) :
    expense n demand w (ks.map fun k => (k,Move.compact)) + ks.length ≤
      expense n demand w (ks.map fun k => (k,dropTrace n k true)) + (ks.map (decision n)).sum := by
  induction ks generalizing w with
  | nil => simp
  | cons k ks ih =>
    have e := bounded_loss (ok k List.mem_cons_self) w
    have a := ih (fun j m => ok j (.tail _ m)) false
    rw [List.map_cons,List.map_cons,List.map_cons,List.length_cons,List.sum_cons,expense,expense,
      (drop_ok n k true).2]
    change _ + expense n demand false _ + _ ≤ _
    omega

theorem widths_le (x : World n) (ps : List (Batch n)) :
    ∀ k ∈ widths x ps, k ≤ n := by
  induction ps generalizing x with
  | nil => simp [widths]
  | cons p ps ih =>
    rw [widths]
    split
    · exact ih _
    · rw [List.forall_mem_cons]
      refine ⟨?_,ih _⟩
      have h := (group_spec (clear_blank n) p).2.1.length_le_card
      simp only [List.length_map,Fintype.card_fin] at h
      simp only [width]
      split
      · exact h
      · exact Nat.zero_le _

theorem cheaper_fixed {x : World n} {d : Device n} (h : Correct x d) (ps : List (Batch n))
    (demand : Bool) :
    onlinePaid demand (fun _ _ => .compact) d ps <
      onlinePaid demand (bounded (3*n/4)) d ps + ((widths x ps).map (decision n)).sum + 2 := by
  rw [bounded_eq]
  refine lt_of_eq_of_lt (online_expense h ps demand (fun _ => .compact)) ?_
  have e : onlinePaid demand (chooseBatch true) d ps = _ :=
    online_expense h ps demand (fun k => dropTrace n k true)
  rw [e]
  exact Nat.lt_of_le_of_lt ((Nat.le_add_right _ _).trans
    (compact_le n _ (widths_le x ps) demand d.live)) (Nat.lt_add_of_pos_right (by decide))

end Incremental.Matching.Delay
