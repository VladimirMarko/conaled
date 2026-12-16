import Applications.Durability.RetryBudget
import Examples.StylePolicy

/-! One persistent counter alongside the selected image. Its update can
fail after the caller has received a reply. Read the tail length only
for a successful replay requiring tail access. -/
namespace StyleRepair.Publication.Restart.Maintenance.Budget
open Durability Durability.Publication Journal Handoff Suffix RetryChoice

structure Saved (cap : Nat) where
  image : Image
  units : Fin (cap+1) := 0

def length (i : Image) :=
  match select i with
  | some (.first d) => d.recent.length
  | some (.last d) => d.recent.length
  | none => 0

variable {cap : Nat}

inductive Change (cap : Nat) where
  | set (x : Fin (cap+1))
  | stage
  deriving Repr, DecidableEq

def decideAfter (grain : Nat) (credit : Fin (cap+1)) (tested t : Nat) : Change cap :=
  if tested = 0 then .set 0 else
    let b := grain+1
    let total := credit.val + (tested-1)/b
    if crossed (t+1) 0 (total*b) then .stage
    else if h : total < cap+1 then .set ⟨total,h⟩ else .set credit

def selectAfter (grain : Nat) (s : Saved cap) (tested : Nat) :=
  if tested = 0 then Change.set (cap := cap) 0
  else decideAfter grain s.units tested (length s.image)

def applyChoice (s : Saved cap) (u : Change cap) (ok : Bool) : Saved cap :=
  if ok then match u with
    | .set x => {s with units := x}
    | .stage => ⟨flush s.image,0⟩
  else s

structure Response (cap : Nat) where
  reply : Option Reply
  root : Saved cap
  attempted : Change cap
  tested : Nat

namespace Policy
variable (period : Nat) (choose : Saved cap → Nat → Change cap)

def next (s : Saved cap) (a : Request) : Response cap :=
  let (p,n) := observe period s.image a.action
  let post := {s with image := p.2}
  let action := choose post n
  ⟨p.1,applyChoice post action a.ok,action,n⟩

theorem next_eq {s : Saved cap} {owner : Owner} (h : Valid s.image owner) (a : Request) :
    let u := next period choose s a
    (u.reply,u.root.image.disk) = Suffix.send s.image.disk a.action ∧
    Valid u.root.image (step owner a.action).2 := by
  have e := h.next period a.action
  simp only [next,observe_eq]
  cases a.ok <;> simp only [applyChoice,Bool.false_eq_true,ite_false,ite_true]
  · exact e
  split
  · exact e
  · rw [flush_disk]
    exact ⟨e.1,valid_flush e.2⟩

variable {s : Owner} {j : Saved cap}

def run (j : Saved cap) : List Request → List (Option Reply) × Saved cap
  | [] => ([],j)
  | a :: as =>
    let u := next period choose j a
    let v := run u.root as
    (u.reply :: v.1,v.2)

theorem history (h : Valid j.image s) (xs : List Request) :
    let u := run period choose j xs
    let v := Handoff.run step s (xs.map Request.action)
    u.1 = v.1.map some ∧ Valid u.2.image v.2 := by
  induction xs generalizing j s with
  | nil => exact ⟨rfl,h⟩
  | cons a xs ih =>
    obtain ⟨eq,g⟩ := next_eq period choose h a
    obtain ⟨ans,w⟩ := ih g
    exact ⟨congrArg₂ List.cons ((congrArg Prod.fst eq).trans (h.1.next a.action).1) ans,w⟩

theorem simulates {v : Reference} (h : Valid j.image s) (rep : Handoff.Represents s v)
    (xs : List Request) :
    let u := run period choose j xs
    let t := Handoff.run spec v (xs.map Request.action)
    u.1 = t.1.map some ∧ ∀ k, read u.2.image k = some (inspectFull t.2 k) := by
  obtain ⟨answers,g⟩ := history period choose h xs
  obtain ⟨eq,rel⟩ := rep.history (xs.map Request.action)
  rw [eq] at answers
  exact ⟨answers,fun k => (g.read_eq k).trans (congrArg some (rel.read_eq k))⟩

end Policy

variable (period grain : Nat)

def next (s : Saved cap) (a : Request) : Response cap :=
  Policy.next period (selectAfter grain) s a

def run (s : Saved cap) (xs : List Request) : List (Option Reply) × Saved cap :=
  Policy.run period (selectAfter grain) s xs

theorem next_eq {s : Saved cap} {owner : Owner} (h : Valid s.image owner) (a : Request) :
    let u := next period grain s a
    (u.reply,u.root.image.disk) = Suffix.send s.image.disk a.action ∧
    Valid u.root.image (step owner a.action).2 :=
  Policy.next_eq period (selectAfter grain) h a

variable {s : Owner} {j : Saved cap}

theorem history (h : Valid j.image s) (xs : List Request) :
    let u := run period grain j xs
    let v := Handoff.run step s (xs.map Request.action)
    u.1 = v.1.map some ∧ Valid u.2.image v.2 :=
  Policy.history period (selectAfter grain) h xs

theorem correct {v : Reference} (h : Valid j.image s) (rep : Handoff.Represents s v)
    (xs : List Request) :
    let u := run period grain j xs
    let t := Handoff.run spec v (xs.map Request.action)
    u.1 = t.1.map some ∧ ∀ k, read u.2.image k = some (inspectFull t.2 k) :=
  Policy.simulates period (selectAfter grain) h rep xs

def chargeOne (credit : Fin (cap+1)) (t : Nat) : Change cap → Nat
  | .stage => t+1
  | .set x => if x = credit then 0 else 1

def accumulated (t : Nat) (credit : Fin (cap+1)) : List Nat → Nat
  | [] => 0
  | e :: es =>
    let u := decideAfter 0 credit (e+1) t
    1 + e + chargeOne credit t u + match u with
    | .stage => es.length
    | .set y => accumulated t y es

theorem accumulated_eq (t : Nat) (h : t ≤ cap) (credit : Fin (cap+1)) (es : List Nat) :
    accumulated t credit es = spend (t+1) credit.val es := by
  induction es generalizing credit with
  | nil => rfl
  | cons e es ih =>
    simp only [accumulated,spend,decideAfter,Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel,
      Nat.div_one,Nat.mul_one,crossed,Nat.zero_add,decide_eq_true_eq]
    by_cases bound : t+1 ≤ credit.val + e <;> simp only [bound,ite_true,ite_false]
    · simp [chargeOne,Nat.add_assoc]
    · rw [dite_eq_left (show credit.val + e < cap+1 by omega)]
      simp only [chargeOne,Fin.ext_iff,ih]
      split_ifs <;> omega

theorem repeated_ratio (t e q : Nat) (h : t ≤ cap) :
    accumulated (cap := cap) t 0 (List.replicate (q+1) e) ≤
      2*(e+1 + optimum e q (t+1)) := by
  rw [accumulated_eq t h]
  exact repeated_price _ _ _ (Nat.succ_pos _)


variable {cap period : Nat}

/-- The selected tail stays fixed before purchase, with the same reply
and no residual scan from the consolidated image. -/
structure Stable (period : Nat) (i : Image) (a : Request) (e : Nat) : Prop where
  success : a.ok = true
  tail : observe period i a.action = ((some (.decision (.submitted .replayed)),i),e+1)
  indexed : observe period (flush i) a.action =
    ((some (.decision (.submitted .replayed)),flush i),0)

/-- Use on stable hits only. A zero signal then means one indexed fetch. -/
def replayCost (period : Nat) (s : Saved cap) : List Request → Nat
  | [] => 0
  | a::as =>
    let u := next period 0 s a
    max 1 u.tested + chargeOne s.units (length s.image) u.attempted + replayCost period u.root as

theorem indexed_cost {i : Image} {a : Request} {e : Nat} (h : Stable period i a e) (n : Nat) :
    replayCost period (⟨flush i,0⟩ : Saved cap) (List.replicate n a) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,replayCost]
    simp only [next,Policy.next,h.indexed,selectAfter,ite_true,applyChoice,h.success,chargeOne,ih]
    omega

theorem replayCost_eq {i : Image} {a : Request} {e : Nat} (h : Stable period i a e)
    (n : Nat) (c : Fin (cap+1)) :
    replayCost period (⟨i,c⟩ : Saved cap) (List.replicate n a) =
    accumulated (length i) c (List.replicate n e) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,replayCost,List.replicate_succ,accumulated]
    simp only [next,Policy.next,h.tail,selectAfter,Nat.add_one_ne_zero,ite_false,applyChoice,h.success,ite_true]
    cases decideAfter 0 c (e+1) (length i) <;> simp only [indexed_cost h,ih,List.length_replicate] <;> omega

theorem stable_price {i : Image} {a : Request} {e : Nat} (h : Stable period i a e)
    (fits : length i ≤ cap) (q : Nat) :
    replayCost period (⟨i,0⟩ : Saved cap) (List.replicate (q+1) a) ≤
      2*(e+1 + optimum e q (length i+1)) := by
  rw [replayCost_eq h]
  exact repeated_ratio _ _ _ fits
end StyleRepair.Publication.Restart.Maintenance.Budget
