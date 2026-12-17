import Applications.Matroid.PluckerBand
import Applications.Matroid.PluckerChartField
import Applications.Matroid.PluckerHomogeneous

/-! # The four-label cone over arbitrary bands

The six increasing pairs suffice even over bands with zero divisors. The same
signed permutation argument as for tracts covers every ordering and repetition.
-/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.PluckerBand
open Coefficients Coefficients.Band PluckerCharts PluckerCharts.FieldChart
variable {B C : Type*} [CommMonoidWithZero B] [NullRelation B] [Band B]
  [CommMonoidWithZero C] [NullRelation C] [Band C]

private theorem sign_pair (b : B) : IsNull (b ::ₘ negative 1 * b ::ₘ 0) := by
  rw [mul_comm, ← negative_eq_mul]
  exact null_pair _

/-- All ordered quadratic relations on the alternating extension of a six-tuple. -/
theorem extension_strong_iff (q : Coordinate → B) :
    Strong (r := 2) (fun x => Signed.ordered (negative 1) q (x 0) (x 1)) ↔
      IsNull (quadric q) := by
  let p : (Fin 2 → Fin 4) → B := fun x => Signed.ordered (negative 1) q (x 0) (x 1)
  have h := Signed.terms_iff _ negative_one_mul_self q p (fun _ => rfl)
  constructor
  · intro hs
    exact (h ![0,1,3] ![2]).mp (hs _ _)
  · intro hq x y
    apply (h x y).mpr
    exact Signed.relation_null_of_ordered _ negative_one_mul_self sign_pair
      (Band.scale _) q hq _ _ _ _

def extend (q : PluckerHomogeneous.Point B) : Point B (Fin 4) 2 where
  val x := Signed.ordered (negative 1) q.val (x 0) (x 1)
  repeated x i j hij e := by
    fin_cases i <;> fin_cases j <;> simp_all
  swap x i j hij := by
    fin_cases i <;> fin_cases j <;> simp_all
    all_goals rw [Signed.ordered_swap _ negative_one_mul_self q.val (x 0) (x 1),
      mul_comm, ← negative_eq_mul]
  strong := (extension_strong_iff q.val).mpr q.property

@[simp] theorem extend_pair (q : PluckerHomogeneous.Point B) (i : Coordinate) :
    (extend q).val (pair i) = q.val i := Signed.ordered_pair _ _ _

theorem ordered_restrict (p : Point B (Fin 4) 2) (a b : Fin 4) :
    Signed.ordered (negative 1) (fun i => p.val (pair i)) a b = p.val ![a,b] := by
  have hs (i j : Fin 4) : p.val ![j,i] = negative 1 * p.val ![i,j] := by
    rw [mul_comm, ← negative_eq_mul]
    simpa using p.swap ![i,j] 0 1 (by decide)
  have hr (i : Fin 4) : p.val ![i,i] = 0 := p.repeated _ 0 1 (by decide) rfl
  fin_cases a <;> fin_cases b <;>
    first | rfl | exact (hr _).symm | exact (hs _ _).symm

def restrict (p : Point B (Fin 4) 2) : PluckerHomogeneous.Point B :=
  ⟨fun i => p.val (pair i), by
    apply (extension_strong_iff _).mp
    simpa only [ordered_restrict, tuple_eta] using p.strong⟩

def quadricEquiv : Point B (Fin 4) 2 ≃ PluckerHomogeneous.Point B where
  toFun := restrict
  invFun := extend
  left_inv p := Point.ext fun x => (ordered_restrict p (x 0) (x 1)).trans
    (congrArg p.val (tuple_eta x))
  right_inv q := Subtype.ext (funext (extend_pair q))

theorem quadricEquiv_natural (p : Point B (Fin 4) 2) (f : Hom B C) (i : Coordinate) :
    (quadricEquiv (p.map f)).val i = f ((quadricEquiv p).val i) := rfl

end Applications.Matroid.PluckerBand
