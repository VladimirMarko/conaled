import Applications.Parallel.PrefixDelta
import Applications.Parallel.PrefixReader
import Std.Data.TreeMap

/-! A persistent map per reverse bucket. The comparator makes keys
descend, keeping the next insertion at the front on a single empty queue. -/
namespace Applications.Parallel.PrefixDAG.Sparse
open Search

namespace Reverse
abbrev Bucket := Std.TreeMap Nat Unit (fun x y => compare y x)
abbrev Index := PositiveTrie.Table Bucket

def users (d : Index) (k : Nat) := (PositiveTrie.get d k).keys

def add (d : Index) (i : Nat) : Option Nat → Index
  | none => d
  | some k => PositiveTrie.set d k ((PositiveTrie.get d k).insert i ())

def remove (d : Index) (i : Nat) : Option Nat → Index
  | none => d
  | some k => PositiveTrie.set d k ((PositiveTrie.get d k).erase i)

def includeGate (d : Index) (c : Gate) :=
  add (add d c.rank (source c.left)) c.rank (source c.right)

def build (g : Graph) := g.foldl includeGate (PositiveTrie.empty ∅)

def adjust (d : Index) (i : Nat) (x y : Gate) :=
  let out := missing x y
  let ins := missing y x
  let e := remove (remove d i out.1) i out.2
  add (add e i ins.1) i ins.2

variable {d : Index} {e : Users}

theorem add_spec (h : MatchesUsers (users d) e) (i : Nat) (p : Option Nat) :
    MatchesUsers (users (add d i p)) (link e i p) := by
  intro k j
  rw [mem_link,← h]
  cases p with
  | none => simp [add]
  | some r =>
    by_cases eq : r = k
    · subst r; simp [add,users,Std.TreeMap.mem_insert]
    · simp [add,users,eq]

theorem remove_spec (h : MatchesUsers (users d) e) (i : Nat) (p : Option Nat) :
    MatchesUsers (users (remove d i p)) (unlink e i p) := by
  intro k j
  rw [mem_unlink,← h]
  cases p with
  | none => simp [remove]
  | some r =>
    by_cases eq : r = k
    · subst r; simp [remove,users,Std.TreeMap.mem_erase]; grind
    · simp [remove,users,eq]

theorem adjust_spec (h : MatchesUsers (users d) e) (i : Nat) (x y : Gate) :
    MatchesUsers (users (adjust d i x y)) (delta e i x y) :=
  add_spec (add_spec (remove_spec (remove_spec h i _) i _) i _) i _

theorem build_spec (g : Graph) : MatchesUsers (users (build g)) (directory g) := by
  have fold (xs : List Gate) (d : Index) (e : Users) (h : MatchesUsers (users d) e) :
      MatchesUsers (users (xs.foldl includeGate d)) (xs.foldl register e) := by
    induction xs generalizing d e with
    | nil => exact h
    | cons c _ ih => exact ih _ _ (add_spec (add_spec h c.rank (source c.left)) c.rank (source c.right))
  rw [build,directory,← Array.foldl_toList,← Array.foldl_toList]
  exact fold _ _ _ (by intro k i; simp [users])

theorem notification_cost (b : Bucket) :
    (notify [] b.keys).2 = b.size - 1 := by
  rw [notify_descending,Std.TreeMap.length_keys]
  exact b.ordered_keys.imp (by intro i j h; exact compare_lt_iff_lt.mp h)

end Reverse

end Applications.Parallel.PrefixDAG.Sparse
