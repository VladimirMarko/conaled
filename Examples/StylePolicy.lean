import Examples.StyleMaintenance
import Applications.Durability.RetryChoice

/-! Maintenance follows an ordinary reply. Its selector can fail
independently after staging and before becoming visible. -/
namespace StyleRepair.Publication.Restart.Maintenance
open Durability Durability.Publication Journal Handoff Suffix

inductive Rule where
  | fixed
  | immediate (minimum : Nat)
  | second
  | volatile
  deriving DecidableEq, Repr

structure Root where
  image : Image
  seen : Bool := false

inductive Update where
  | skip
  | remember (bit : Bool)
  | merge
  deriving DecidableEq, Repr

def remember (old next : Bool) :=
  if old = next then Update.skip else .remember next

def threshold (seen : Bool) (tested : Nat) :=
  if tested = 0 then remember seen false
  else if seen then .merge else .remember true

/-- Count qualifying prefix misses, independent of which tail key hit.
The volatile rule starts each request with zero prior observations. -/
def choose (r : Rule) (seen : Bool) (tested : Nat) : Update :=
  match r with
  | .fixed => .skip
  | .immediate n => if 0 < tested ∧ n ≤ tested then .merge else .skip
  | .second => threshold seen tested
  | .volatile =>
    match threshold false tested with
    | .remember _ => .skip
    | u => u

theorem volatile_eq (b : Bool) (n : Nat) : choose .volatile b n = .skip := by
  cases n <;> rfl

def commit (j : Root) (u : Update) (ok : Bool) : Root :=
  if ok then
    match u with
    | .skip => j
    | .remember b => {j with seen := b}
    | .merge => ⟨flush j.image,false⟩
  else j

theorem commit_eq (j : Root) (u : Update) (ok : Bool) :
    (commit j u ok).image.disk = j.image.disk := by
  cases ok <;> cases u <;> first | rfl | exact flush_disk _

theorem valid_commit {s : Owner} {j : Root} (h : Valid j.image s) (u : Update) (ok : Bool) :
    Valid (commit j u ok).image s := by
  cases ok <;> cases u <;> first | exact h | exact valid_flush h

structure Request where
  action : Action
  ok : Bool := true

structure Result where
  reply : Option Reply
  root : Root
  attempted : Update
  tested : Nat

def dispatch (period : Nat) (r : Rule) (j : Root) (a : Request) : Result :=
  let (p,n) := observe period j.image a.action
  let u := choose r j.seen n
  ⟨p.1,commit ⟨p.2,j.seen⟩ u a.ok,u,n⟩

variable {s : Owner} {j : Root} (period : Nat) (r : Rule)

theorem dispatch_eq (h : Valid j.image s) (a : Request) :
    let u := dispatch period r j a
    (u.reply,u.root.image.disk) = Suffix.send j.image.disk a.action ∧
    Valid u.root.image (step s a.action).2 := by
  have t := h.next period a.action
  dsimp only [dispatch]
  rw [commit_eq]
  refine ⟨?_,valid_commit ?_ _ _⟩
  · simp only [observe_eq]
    exact t.1
  · simp only [observe_eq]
    exact t.2

def run (j : Root) : List Request → List (Option Reply) × Root
  | [] => ([],j)
  | a :: as =>
    let u := dispatch period r j a
    let v := run u.root as
    (u.reply :: v.1,v.2)

theorem history (h : Valid j.image s) (xs : List Request) :
    let u := run period r j xs
    let v := Handoff.run step s (xs.map Request.action)
    u.1 = v.1.map some ∧ Valid u.2.image v.2 := by
  induction xs generalizing j s with
  | nil => exact ⟨rfl,h⟩
  | cons a xs ih =>
    obtain ⟨eq,g⟩ := dispatch_eq period r h a
    obtain ⟨ans,w⟩ := ih g
    exact ⟨congrArg₂ List.cons ((congrArg Prod.fst eq).trans (h.1.next a.action).1) ans,w⟩

theorem correct {v : Reference} (h : Valid j.image s) (rep : Handoff.Represents s v)
    (xs : List Request) :
    let u := run period r j xs
    let t := Handoff.run spec v (xs.map Request.action)
    u.1 = t.1.map some ∧ ∀ k, read u.2.image k = some (inspectFull t.2 k) := by
  obtain ⟨answers,g⟩ := history period r h xs
  obtain ⟨eq,rel⟩ := rep.history (xs.map Request.action)
  rw [eq] at answers
  exact ⟨answers,fun k => (g.read_eq k).trans (congrArg some (rel.read_eq k))⟩

theorem replay_eq (h : Valid j.image s) (xs : List Request) :
    Suffix.replay j.image.disk (xs.map Request.action) =
      some ((Handoff.run step s (xs.map Request.action)).1,(run period r j xs).2.image.disk) := by
  induction xs generalizing j s with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨eq,g⟩ := dispatch_eq period r h a
    have d := congrArg Prod.snd eq
    dsimp only at d
    simp only [List.map_cons,Suffix.replay,(h.1.next a.action).1,← d,ih g,Handoff.run,run]
    rfl

/-- A deterministic reader starting every retry at the same state
has no evidence of the number of previous retries. -/
theorem repeated (a : Request) (same : (dispatch period r j a).root = j) (n : Nat) :
    run period r j (List.replicate n a) =
      (List.replicate n (dispatch period r j a).reply,j) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,run,same,ih]

theorem merge_iff (a : Exact.Attempt) (ok : Bool) (v : Catalog)
    (e : select j.image = some v) :
    (dispatch period (.immediate 1) j ⟨.offer a,ok⟩).attempted = .merge ↔
      (send period j.image (.offer a)).1 = some (.decision (.submitted .replayed)) ∧
      ConsultsTail v a.request.key := by
  rw [← eligible _ _ _ _ e]
  simp only [dispatch,choose]
  split <;> grind

end StyleRepair.Publication.Restart.Maintenance
