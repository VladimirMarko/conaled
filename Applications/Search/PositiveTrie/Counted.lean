import Applications.Numerals.PositiveKeys
import Applications.Search.PositiveTrie.Basic

/-! Natural addresses and counted access to a persistent positive trie. -/
namespace Search.PositiveTrie
open Numerals.PositiveKeys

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

variable {V : Type}

def get (t : Table V) (i : Nat) := lookup (binary i) t

def set (t : Table V) (i : Nat) (v : V) := insert (binary i) v t

@[simp] theorem get_empty (d : V) (i : Nat) : get (empty d) i = d :=
  lookup_empty ..

@[simp] theorem get_set (t : Table V) (i j : Nat) (v : V) :
    get (set t i v) j = if i = j then v else get t j := by
  split
  · subst j; exact lookup_insert_same ..
  · rename_i ne
    apply lookup_insert_other
    rw [binary_eq,binary_eq]
    exact fun eq => ne (encode_injective eq.symm)

end Search.PositiveTrie
