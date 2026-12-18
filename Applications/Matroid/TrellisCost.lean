import Applications.Matroid.SubsetWork
import Applications.Matroid.CodeTrellisWidth
import Applications.Matroid.ColumnReduction

/-! # Peak cut dimension and total binary decoder work -/
set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.TrellisOrder
open FieldPlucker ColumnReduction SubsetOrder Module

inductive Objective
  | peak
  | tests
  | penalized (cap penalty : ℕ)
  deriving Repr

def charge (o : Objective) (d t : ℕ) : ℕ :=
  match o with
  | .peak => max d t
  | .tests => 2 * 2 ^ d + t
  | .penalized w p => 2 * 2 ^ d + t + if d ≤ w then 0 else p

variable {k E : Type*} [Field k] (C : Submodule k (E → k))

/-- The unprocessed suffix specifies the same state dimension as the prefix. -/
noncomputable def dimension (xs : List E) : ℕ := finrank k (CodeState C (labels xs))

noncomputable def cost (o : Objective) (xs : List E) (t : ℕ) : ℕ :=
  charge o (dimension C xs) t

noncomputable def price (o : Objective) : List E → ℕ := score (cost C o)

theorem law (o : Objective) : Law (cost C o) where
  perm := by
    intro xs ys hp t
    exact congrArg (fun S ↦ charge o (finrank k (CodeState C S)) t)
      (show labels xs = labels ys from Set.ext fun _ ↦ hp.mem_iff)
  mono xs a b h := by
    cases o <;> simp only [cost,charge] <;> omega

theorem price_cons (o : Objective) (x : E) (xs : List E) :
    price C o (x :: xs) = charge o (dimension C (x :: xs)) (price C o xs) := rfl

theorem no_penalty (xs : List E) {w : ℕ} (h : price C .peak xs ≤ w) (p : ℕ) :
    price C (.penalized w p) xs = price C .tests xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [price_cons,charge,max_le_iff] at h
    rw [price_cons,price_cons,charge,charge,ite_eq_left h.1,ih h.2,Nat.add_zero]

theorem below_penalty (xs : List E) {w p : ℕ} (h : price C (.penalized w p) xs < p) :
    price C .peak xs ≤ w := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [price_cons,charge] at h
    rw [price_cons,charge,max_le_iff]
    split at h
    · exact ⟨by assumption,ih (by omega)⟩
    omega

end Applications.Matroid.TrellisOrder
