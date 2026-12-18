import Applications.Matroid.PivotTariff
import Applications.Memoization.OrderedSweep

/-! # One working vector per pivot search

Capture the old pivot ratio once. The update then reads only the current
entry of its destination. Retained columns are separate read-only inputs.
-/
set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.PivotScan
open Applications.Memoization.OrderedSweep
universe u w
variable {k : Type u} {E : Type w} {r : Nat}
variable [Sub k] [Mul k] (divide : k → k → k)

def update (i : Fin r) (b x : Vector k r) : Vector k r :=
  let ratio := divide (x.get i) (b.get i)
  sweep (fun j y => y.get j - ratio * b.get j) x

theorem update_eq (i : Fin r) (b x : Vector k r) :
    update divide i b x =
      Vector.ofFn (fun j => x.get j - divide (x.get i) (b.get i) * b.get j) := by
  apply sweep_eq
  intro j y h
  dsimp only
  rw [h j (Nat.le_refl _)]

def fused : Bank k r → (Fin r → k) → Vector k r
  | [], y => Vector.ofFn y
  | (i,b) :: bs, y => update divide i b (fused bs y)

theorem fused_eq (bs : Bank k r) (y : Fin r → k) :
    fused divide bs y = eager divide bs y := by
  induction bs with
  | nil => rfl
  | cons t bs ih =>
    cases t
    rw [fused,update_eq,ih]
    rfl

variable [Zero k] [DecidableEq k] (v : E → Fin r → k)

def fusedStep (s : History k E r) (e : E) : History k E r :=
  let b := fused divide s.bank (v e)
  match ((List.finRange r).find? fun i => decide (b.get i ≠ 0)).map (fun i => (i,b)) with
  | none => s
  | some (i,c) => ⟨(e,i) :: s.pivots,(i,c) :: s.bank⟩

theorem fusedStep_eq : fusedStep divide v = advance divide v (fun _ => .eager) := by
  funext s e
  simp only [fusedStep,fused_eq,advance,attempt]
  rfl

def fusedTrace (xs : List E) :=
  (xs.foldl (fusedStep divide v) ⟨[],[]⟩).pivots.reverse

theorem fusedTrace_eq (xs : List E) :
    fusedTrace divide v xs = trace divide v .composed xs := by
  rw [fusedTrace,fusedStep_eq]
  exact adaptiveTrace_eq _ _ _ _

namespace Tariff

/-- Every scalar payload slot written costs an extra w, including
initialization and repeated writes to the same destination. -/
def withWrites (fee w d : Nat) (hit : Option (Fin r)) (m : Storage) :=
  price fee d hit m + w * allocated d hit m

def fusedPrice (fee w d : Nat) (hit : Option (Fin r)) :=
  fee * arithmetic r d .eager + r + probes hit + w * ((d+1)*r)

theorem eager_saving (fee w d : Nat) (hit : Option (Fin r)) :
    fusedPrice fee w d hit + d*r = withWrites fee w d hit .eager := by
  simp only [fusedPrice,withWrites,price,allocated,Nat.succ_mul]
  omega

/-- With free writes, allocation and arithmetic both favour the working
vector over frozen multipliers on successful columns. -/
theorem accepted (fee d : Nat) (i : Fin r) :
    fusedPrice fee 0 d (some i) ≤ price fee d (some i) .frozen := by
  have h : d ≤ d*d := by
    cases d with
    | zero => exact Nat.zero_le _
    | succ n => rw [Nat.mul_succ]; omega
  have ha : arithmetic r d .eager ≤ arithmetic r d .frozen := by
    simp only [arithmetic,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm d 2,
      Nat.mul_left_comm r 2,Nat.mul_comm r d]
    omega
  have := Nat.mul_le_mul_left fee ha
  simp only [fusedPrice,price,allocated,retained,Nat.zero_mul]
  omega

end Tariff
end Applications.Matroid.PivotScan
