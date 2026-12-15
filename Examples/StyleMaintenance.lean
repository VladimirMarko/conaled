import Examples.StyleRestartWork

/-! Record the origin of an answer during the same lookup used to
serve an offer. Preserve the normal journal transition exactly. -/
namespace StyleRepair.Publication.Restart.Maintenance
open Durability Durability.Publication Journal Handoff Suffix

variable {P : Type}

/-- The second component counts tail records tested. Prefix hits
return zero. A miss may have tested every record in the tail. -/
def search (d : Directory P) (k : Key) : Option (Record P) × Nat :=
  match Search.PositiveTrie.lookup (address k) d.table with
  | some e => (some e,0)
  | none => Exact.countedFind k d.recent.reverse

theorem search_eq (d : Directory P) (k : Key) : (search d k).1 = d.find k := by
  unfold search Directory.find
  cases Search.PositiveTrie.lookup (address k) d.table
  · exact Exact.countedFind_eq _ _
  · rfl

def tagged (v : Catalog) (k : Key) : Owner × Nat :=
  match v with
  | .first d =>
    let u := search d k
    (.first u.1.toList,u.2)
  | .last d =>
    let u := search d k
    (.last u.1.toList,u.2)

theorem tagged_eq (v : Catalog) (k : Key) : (tagged v k).1 = project v k := by
  cases v <;> simp only [tagged,project,search_eq]

/-- Only successful replays qualify. A fresh admission, refusal,
conflict or activation gives no retry signal. -/
def signal (r : Option Reply) (n : Nat) :=
  match r with
  | some (.decision (.submitted .replayed)) => n
  | _ => 0

def observe (period : Nat) (i : Image) (a : Action) : (Option Reply × Image) × Nat :=
  match (issue a).1 with
  | .activate _ => (send period i a,0)
  | .offer q w =>
    match select i with
    | none => (cold i.disk a,0)
    | some v =>
      let t := tagged v q.key
      let u := serve period i.disk v (.offer q w) (issue a).2 t.1
      (u,signal u.1 t.2)

theorem observe_eq (period : Nat) (i : Image) (a : Action) :
    (observe period i a).1 = send period i a := by
  unfold observe
  cases e : (issue a).1 with
  | activate => rfl
  | offer q w =>
    unfold send
    cases select i <;> simp only [e,tagged_eq]

def consolidate : Catalog → Catalog
  | .first d => .first d.flush
  | .last d => .last d.flush

theorem matches_consolidate {v : Catalog} {s : Owner} (h : Matches v s) :
    Matches (consolidate v) s := by
  cases v <;> cases s <;> simp only [Matches,consolidate] at h ⊢
  all_goals exact fun k => (Directory.find_flush _ k).trans (h k)

def flush (i : Image) : Image :=
  match select i with
  | some v => install i.disk (consolidate v)
  | none => i

theorem flush_disk (i : Image) : (flush i).disk = i.disk := by
  unfold flush
  split <;> rfl

theorem valid_flush {i : Image} {s : Owner} (h : Valid i s) : Valid (flush i) s := by
  unfold flush
  split
  · next e => exact valid_install h.1 (matches_consolidate (h.2 _ e))
  · exact h

theorem search_positive (d : Directory P) (k : Key) :
    0 < (search d k).2 ↔ Search.PositiveTrie.lookup (address k) d.table = none ∧
      d.recent ≠ [] := by
  unfold search
  cases Search.PositiveTrie.lookup (address k) d.table with
  | some => simp
  | none =>
    have iff : d.recent ≠ [] ↔ d.recent.reverse ≠ [] := by simp
    rw [iff]
    cases d.recent.reverse with
    | nil => simp [Exact.countedFind]
    | cons e es =>
      by_cases eq : e.key = k <;> simp [Exact.countedFind,eq]

def ConsultsTail (v : Catalog) (k : Key) : Prop :=
  match v with
  | .first d => Search.PositiveTrie.lookup (address k) d.table = none ∧ d.recent ≠ []
  | .last d => Search.PositiveTrie.lookup (address k) d.table = none ∧ d.recent ≠ []

theorem tagged_positive (v : Catalog) (k : Key) :
    0 < (tagged v k).2 ↔ ConsultsTail v k := by
  cases v <;> exact search_positive _ _

theorem signal_positive (r : Option Reply) (n : Nat) :
    0 < signal r n ↔ r = some (.decision (.submitted .replayed)) ∧ 0 < n := by
  unfold signal
  split <;> simp_all

theorem eligible (period : Nat) (i : Image) (a : Exact.Attempt) (v : Catalog)
    (e : select i = some v) :
    0 < (observe period i (.offer a)).2 ↔
      (send period i (.offer a)).1 = some (.decision (.submitted .replayed)) ∧
      ConsultsTail v a.request.key := by
  rw [← observe_eq]
  simp only [observe,issue,e,signal_positive,tagged_positive]

end StyleRepair.Publication.Restart.Maintenance
