import Applications.Matroid.AdaptivePivot

/-! # Quoting a pivot step before the residual is known

This source schedule charges scalar arithmetic, zero tests and allocated
payload slots. The bank is shared across policies. No heap or time model.
-/
set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.PivotScan
namespace Tariff
variable {k : Type} {r : Nat}

def probes : Option (Fin r) → Nat
  | none => r
  | some i => i.val + 1

def suffix : Option (Fin r) → Nat
  | none => 0
  | some i => r - (i.val + 1)

def retained : Option (Fin r) → Nat
  | none => 0
  | some _ => r

theorem evaluations (hit : Option (Fin r)) : probes hit + suffix hit = r := by
  cases hit with
  | none => rfl
  | some i => simp only [probes,suffix]; omega

/-- Count a multiply and subtraction per term and a division per coefficient.
A row in the coefficient pass traverses only the already frozen tail. -/
def prep : Bank k r → Nat
  | [] => 0
  | _ :: bs => prep bs + (2 * bs.length + 1)

theorem square (bs : Bank k r) : prep bs = bs.length * bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [prep,ih,List.length_cons,Nat.succ_mul,Nat.mul_succ]
    omega

theorem terms [Sub k] [Mul k] (divide : k → k → k) (y : Fin r → k) (bs : Bank k r) :
    (freeze divide y bs).length = bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b; simp only [freeze,List.length_cons,ih]

theorem frozen_arithmetic (bs : Bank k r) (hit : Option (Fin r)) :
    prep bs + (probes hit + suffix hit) * (2 * bs.length) =
      bs.length * bs.length + r * (2 * bs.length) := by
  rw [evaluations,square]

/-- The eager route copies the source, then allocates once per pivot.
Each frozen record holds one scalar and one reference to an existing column. -/
def allocated (d : Nat) (hit : Option (Fin r)) : Storage → Nat
  | .eager => (d+1)*r
  | .frozen => 2*d + retained hit

def arithmetic (r d : Nat) : Storage → Nat
  | .eager => d * (1 + 2*r)
  | .frozen => d*d + r*(2*d)

def price (fee d : Nat) (hit : Option (Fin r)) (m : Storage) :=
  fee * arithmetic r d m + allocated d hit m + probes hit

/-- Charge a full search and a retained vector even before seeing the input. -/
def quote (fee r d : Nat) (m : Storage) :=
  fee * arithmetic r d m + (match m with
    | .eager => (d+1)*r
    | .frozen => 2*d+r) + r

def select (fee r d : Nat) : Storage :=
  if quote fee r d .frozen < quote fee r d .eager then .frozen else .eager

theorem bound (fee d : Nat) (hit : Option (Fin r)) (m : Storage) :
    price fee d hit m ≤ quote fee r d m := by
  cases m <;> cases hit <;> simp only [price,allocated,probes,retained,quote] <;> omega

theorem cheapest (fee r d : Nat) (m : Storage) :
    quote fee r d (select fee r d) ≤ quote fee r d m := by
  unfold select
  split <;> cases m <;> omega

/-- This bound compares the chosen implementation with either advance quote.
An oracle that knows about rejection in advance can sometimes do better. -/
theorem selected_bound (fee d : Nat) (hit : Option (Fin r)) (m : Storage) :
    price fee d hit (select fee r d) ≤ quote fee r d m :=
  Nat.le_trans (bound fee d hit _) (cheapest fee r d m)

/-- Charge the result of an actual attempt, comparing with a policy that
would discover exactly the same pivot or rejection. -/
theorem attempt_bound [Sub k] [Mul k] [Zero k] [DecidableEq k] (divide : k → k → k)
    (bs : Bank k r) (y : Fin r → k) (fee : Nat) (m : Storage) :
    let d := bs.length
    let a := select fee r d
    let result := attempt divide bs y a
    result = attempt divide bs y m ∧
      price fee d (result.map Prod.fst) a ≤ quote fee r d m := by
  refine ⟨?_,selected_bound _ _ _ _⟩
  exact (attempt_eq divide bs y _).trans (attempt_eq divide bs y m).symm

end Tariff
end Applications.Matroid.PivotScan
