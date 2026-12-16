import Examples.RetryBudget
import Examples.StylePolicyWork

/-! Restart from the same paid prefix. Isolate selector failures
from staged node writes and distinguish variable ranks. -/
namespace StyleRepair.Publication.Restart.Maintenance.Budget
open Durability Durability.Publication Journal Handoff Suffix RetryChoice Evolution

private theorem retained_reads (cap p g : Nat) (xs : List Request) :
    let u := run p g (⟨boot,0⟩ : Saved cap) xs
    let t := Handoff.run spec (.first [saved prior]) (xs.map Request.action)
    u.1 = t.1.map some ∧ ∀ k, read u.2.image k = some (inspectFull t.2 k) :=
  correct p g (valid_rebuild (initial_holds _)) (.first [saved prior]) xs

private theorem ten (q : Nat) :
    accumulated (cap := 31) 31 0 (List.replicate (q+1) 9) ≤
      2*(10 + optimum 9 q 32) := repeated_ratio _ _ _ (by decide)

private theorem changing (es : List Nat) (h : ∀ e ∈ es, e < 31) :
    accumulated (cap := 31) 31 0 es ≤ 3*(es.length + min es.sum 32) := by
  rw [accumulated_eq _ (by decide)]
  exact variable_price _ _ (by decide) fun e he => by have := h e he; omega

variable {cap : Nat}

def attempted (u : Response cap) (s : Saved cap) : Update :=
  match u.attempted with
  | .stage => .merge
  | .set k => if k = s.units then .skip else .remember true

structure Audit where
  traffic : Traffic := {work := {}}
  failed : Nat := 0
  traversed : Nat := 0

def price (g : Nat) (s : Saved cap) (t : Audit) : List Request → Option (Saved cap × Audit)
  | [] => some (s,t)
  | a :: xs => do
    let some owner := reload s.image.disk | none
    let u := next 64 g s a
    guard (u.reply == some (step owner a.action).1)
    let act := attempted u s
    let bill := account t.traffic 64 ⟨s.image,false⟩ owner a ⟨u.reply,⟨u.root.image,false⟩,act,u.tested⟩
    let failure := !a.ok && act != .skip
    let visits := if u.tested = 0 then 0 else length (send 64 s.image a.action).2
    price g u.root ⟨bill,t.failed + failure.toNat,t.traversed + visits⟩ xs

def columns (i : Image) (credit : Nat) (t : Audit) :=
  let b := t.traffic
  let w := totals b
  [w.fetches,w.probes,w.tailReads,t.traversed,w.maintenance,w.paths,b.flags,b.merges,
          t.failed,credit,retained i,w.fetches + b.flags + b.merges + t.failed]

def row (cap g : Nat) (j : Image) (xs : List Request) : Except String (List Nat) := do
  let some (s,t) := price g (⟨j,0⟩ : Saved cap) {} xs | throw "invalid retry"
  return columns s.image s.units.val t

def oldRow (r : Rule) (j : Root) (xs : List Request) : Except String (List Nat) := do
  unless xs.all Request.ok do throw "failed selector unsupported"
  let some (s,t) := Maintenance.price 64 r j {work := {}} xs | throw "old replay"
  return columns s.image s.seen.toNat {traffic := t}

private theorem jump :
    spend 32 0 [1,30,30] = 98 ∧ [1,30,30].length + [1,30,30].sum ≥ 36 :=
  large_last 31 (by decide)

def report : Except String (List (List Nat)) := do
  let some (j,_) := trial 64 .fixed (burst 9 0) | throw "missing base"
  let rep := fun n => List.replicate n (hot 9)
  let mut rows := []
  for q in [1,3,4,42] do
    let r ← row 31 0 j.image (rep q)
    unless r.getLast? == some (accumulated (cap := 31) 31 0 (List.replicate q 9)) do
      throw "meter mismatch"
    rows := r :: rows
  let fail := {hot 9 with ok := false}
  return rows.reverse ++ [← row 7 3 j.image (rep 42),
    ← row 7 3 j.image (List.replicate 42 (hot 3)),
    ← row 31 0 j.image (List.replicate 42 (hot 3)),
    ← row 31 0 j.image (rep 3 ++ [indexed,hot 9]),
    ← row 31 0 j.image (rep 3 ++ [{indexed with ok := false},hot 9]),
    ← row 31 0 j.image (rep 3 ++ [fail,hot 9]),
    ← row 31 0 j.image (rep 3 ++ List.replicate 16 fail),
    ← row 31 0 j.image [hot 1,hot 30,hot 30],
    ← row 31 0 j.image (List.replicate 42 (hot 0)),
    ← oldRow .fixed j (rep 42), ← oldRow (.immediate 2) j (rep 42), ← oldRow .second j (rep 42),
    ← oldRow .second j (rep 2), ← row 31 0 j.image (rep 2)]
def display : IO Unit := do
  match report with
  | .ok rows => for r in rows do IO.println s!"{r}"
  | .error e => throw (IO.userError e)

open Durability.RetryChoice

private theorem small_selector (step : Bool → Option Bool) (s : Bool) :
    ∃ q, 2*(4 + optimum 3 q 32) < floorCost step 3 32 s (q+1) := by
  have sz : HoldsAtMost Bool 2 := by
    intro n f h
    simpa using Fintype.card_le_of_injective f (show Function.Injective f from fun _ _ => h _ _)
  obtain ⟨q,h⟩ := limited_loss step (k := 2) (fee := 32) (extra := 3)
    sz (by decide) (by decide) s
  exact ⟨q,h _ (floorCost_lower step 3 32 _ _)⟩

open Durability Durability.Publication Journal Handoff Suffix RetryChoice

private def sample := (Maintenance.run 64 .fixed origin (requests (Warm.interruptions 31))).2.image

-- The 31-offer conversion reaches the default recursion limit in each specialization.

set_option maxRecDepth 2000 in
private theorem ranks : Stable 64 sample (hot 9) 9 :=
  ⟨rfl,rfl,rfl⟩

set_option maxRecDepth 2000 in
private theorem hot_bound (q : Nat) :
    replayCost 64 (⟨sample,0⟩ : Saved 31) (List.replicate (q+1) (hot 9)) ≤
      2*(10 + optimum 9 q 32) :=
  stable_price ranks (Nat.le_refl 31) q
end StyleRepair.Publication.Restart.Maintenance.Budget
