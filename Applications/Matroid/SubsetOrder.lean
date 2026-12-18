module

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.Nodup

/-! # Exact order search with one entry per subset -/
@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.SubsetOrder
variable {E : Type*} {n : ℕ} (p : E ≃ Fin n)

structure Entry (E : Type*) where
  value : ℕ
  order : List E
  deriving Repr

def empty : Entry E := ⟨0,[]⟩

/-- Numeric mask order is a topological order for single deletions. -/
def members (m : ℕ) : List E :=
  ((List.finRange n).filter (fun i ↦ m.testBit i.val)).map p.symm

def erase (m : ℕ) (x : E) : ℕ := m &&& ((2 ^ n - 1) ^^^ (2 ^ (p x).val))

theorem mem_members (m : ℕ) (x : E) : x ∈ members p m ↔ m.testBit (p x).val := by
  simp [members,Equiv.symm_apply_eq]

theorem nodup (m : ℕ) : (members p m).Nodup :=
  ((List.nodup_finRange n).filter _).map p.symm.injective

theorem mem_erase (m : ℕ) (x y : E) :
    y ∈ members p (erase p m x) ↔ y ∈ members p m ∧ y ≠ x := by
  simp only [mem_members,erase,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow,
    Nat.testBit_two_pow_sub_one,decide_eq_true (p y).isLt]
  simp [Fin.val_inj,ne_comm]

theorem erase_lt {m : ℕ} {x : E} (hx : x ∈ members p m) : erase p m x < m := by
  refine lt_of_le_of_ne (show erase p m x ≤ m from Nat.and_le_left) ?_
  intro he
  have h : x ∈ members p (erase p m x) := by rw [he]; exact hx
  exact (mem_erase p m x x |>.mp h).2 rfl

theorem mem_full (x : E) : x ∈ members p (2 ^ n - 1) := by
  simp [mem_members,Nat.testBit_two_pow_sub_one]

variable (step : List E → ℕ → ℕ)

/-- Charge the remaining set before removing its first element. -/
def score : List E → ℕ
  | [] => 0
  | x :: xs => step (x :: xs) (score xs)

def prefer (a b : Entry E) : Entry E := if b.value < a.value then b else a

abbrev Extra (E : Type*) := E → List E → ℕ → ℕ

def free : Extra E := fun _ _ t ↦ t

def candidate (t : Array (Entry E)) (m : ℕ) (x : E) (extra : Extra E := free) : Entry E :=
  let r := t.getD (erase p m x) empty
  ⟨extra x r.order r.value,x :: r.order⟩

/-- Compare each transition including the optional choice-dependent
charge. Apply the common charge only once, to the winning candidate. -/
def row (t : Array (Entry E)) (m : ℕ) (extra : Extra E := free) : Entry E :=
  match members p m with
  | [] => empty
  | x :: xs =>
    let f := fun y ↦ candidate p t m y extra
    let best := (xs.map f).foldl prefer (f x)
    ⟨step (x :: xs) best.value,best.order⟩

def build (k : ℕ) (extra : Extra E := free) : Array (Entry E) :=
  (List.range k).foldl (fun t m ↦ t.push (row p step t m extra)) #[]

def solve (extra : Extra E := free) : Entry E :=
  (build p step (2 ^ n) extra).getD (2 ^ n - 1) empty

end Applications.Matroid.SubsetOrder
