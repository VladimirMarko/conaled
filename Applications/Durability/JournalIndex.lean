import Applications.Durability.Publication
import Applications.Numerals.PositiveKeys
import Applications.Search.PositiveTrie.Basic
import Mathlib.Data.Nat.Pairing

/-! A volatile first-match index. The ordered history remains available
for commands that depend on more than one key. -/
namespace Durability.Publication.Journal
open Numerals.PositiveKeys Search

abbrev Key := Nat × Nat

/-- Use binary recursion rather than iterating successor n times. -/
def binary (n : Nat) :=
  match Num.ofNat' (n+1) with
  | .pos p => p
  | .zero => PosNum.one

theorem binary_eq (n : Nat) : binary n = encode n := by
  unfold binary
  rw [← numeric_encode n]
  unfold numeric
  rw [PosNum.of_to_nat']

def address (k : Key) := binary (Nat.pair k.1 k.2)

theorem address_injective : Function.Injective address := by
  intro k l eq
  simp only [address,binary_eq,encode_injective.eq_iff,Nat.pair_eq_pair] at eq
  exact Prod.ext eq.1 eq.2

variable {P : Type}

abbrev Index (P : Type) := PositiveTrie.Table (Option (Record P))

def put (e : Record P) (t : Index P) :=
  PositiveTrie.insert (address e.key) (some e) t

def make (h : List (Record P)) : Index P :=
  h.foldr put (PositiveTrie.empty none)

theorem get_put (k : Key) (e : Record P) (t : Index P) :
    PositiveTrie.lookup (address k) (put e t) =
      if e.key = k then some e else PositiveTrie.lookup (address k) t := by
  unfold put
  split
  · subst k; exact PositiveTrie.lookup_insert_same ..
  · rename_i ne
    exact PositiveTrie.lookup_insert_other _ _ _ _ (fun h => ne (address_injective h.symm))

theorem get_make (k : Key) (h : List (Record P)) :
    PositiveTrie.lookup (address k) (make h) = lookup k h := by
  induction h with
  | nil => exact PositiveTrie.lookup_empty ..
  | cons e es ih =>
    change PositiveTrie.lookup _ (put e (make es)) = _
    rw [get_put,ih,lookup]

def probe {V : Type} (d : V) : PosNum → BinaryTree V → V × Nat
  | _, .nil => (d,0)
  | .one, .node x _ _ => (x,1)
  | .bit0 k, .node _ l _ =>
    let r := probe d k l
    (r.1,r.2+1)
  | .bit1 k, .node _ _ r =>
    let u := probe d k r
    (u.1,u.2+1)

def depth : PosNum → Nat
  | .one => 1
  | .bit0 k | .bit1 k => depth k + 1

theorem probe_eq {V : Type} (d : V) (k : PosNum) (t : BinaryTree V) :
    (probe d k t).1 = PositiveTrie.look d k t ∧ (probe d k t).2 ≤ depth k := by
  induction k generalizing t with
  | one => cases t <;> exact ⟨rfl,by simp [probe,depth]⟩
  | bit0 k ih =>
    cases t with
    | nil => exact ⟨rfl,Nat.zero_le _⟩
    | node x l r => exact ⟨(ih l).1,Nat.succ_le_succ (ih l).2⟩
  | bit1 k ih =>
    cases t with
    | nil => exact ⟨rfl,Nat.zero_le _⟩
    | node x l r => exact ⟨(ih r).1,Nat.succ_le_succ (ih r).2⟩

inductive Mode where
  | linear
  | indexed
  deriving Repr, DecidableEq

inductive Rows (P : Type) where
  | linear (ordered : List (Record P))
  | indexed (newest : List (Record P)) (table : Index P)

def load (mode : Mode) (h : List (Record P)) : Rows P :=
  match mode with
  | .linear => .linear h
  | .indexed => .indexed h.reverse (make h)

namespace Rows

def ordered : Rows P → List (Record P)
  | .linear h => h
  | .indexed rev _ => rev.reverse

def find (r : Rows P) (k : Key) :=
  match r with
  | .linear h => lookup k h
  | .indexed _ t => PositiveTrie.lookup (address k) t

def add (r : Rows P) (e : Record P) : Rows P :=
  match r with
  | .linear h => .linear (h ++ [e])
  | .indexed rev t => .indexed (e :: rev) (put e t)

def Good (r : Rows P) := ∀ k, (r.find k) = lookup k r.ordered

@[simp] theorem ordered_load (mode : Mode) (h : List (Record P)) :
    (load mode h).ordered = h := by cases mode <;> simp [load,ordered]

theorem good_load (mode : Mode) (h : List (Record P)) : (load mode h).Good := by
  intro k
  rw [ordered_load]
  cases mode with
  | linear => rfl
  | indexed => exact get_make k h

@[simp] theorem ordered_add (r : Rows P) (e : Record P) :
    (r.add e).ordered = r.ordered ++ [e] := by cases r <;> simp [ordered,add]

private theorem fresh_lookup (e : Record P) (h : List (Record P))
    (absent : lookup e.key h = none) (k : Key) :
    lookup k (h ++ [e]) = if e.key = k then some e else lookup k h := by
  induction h with
  | nil => simp [lookup]
  | cons x xs ih =>
    simp only [lookup] at absent
    split at absent
    · contradiction
    · rename_i ne
      simp only [List.cons_append,lookup,ih absent]
      split_ifs <;> first | rfl | grind

theorem Good.add {r : Rows P} (g : r.Good) {e : Record P}
    (absent : lookup e.key r.ordered = none) : (r.add e).Good := by
  intro k
  cases r with
  | linear => rfl
  | indexed rev t =>
    have eq := g k
    rw [ordered_add,fresh_lookup e _ absent]
    change PositiveTrie.lookup (address k) t = _ at eq
    exact (get_put k e t).trans (by rw [eq])

theorem Good.restrict {r : Rows P} (g : r.Good) (k : Key) :
    lookup k (r.find k).toList = lookup k r.ordered := by
  rw [g k]
  cases hit : lookup k r.ordered with
  | none => rfl
  | some e => simp [lookup,(lookup_some hit).2]

end Rows
end Durability.Publication.Journal
