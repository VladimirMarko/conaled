import Applications.Matroid.GrassmannPlucker
import Mathlib.Tactic

/-! # Field-valued Plücker coordinates

The rank-two constructor uses actual determinants. Arbitrary-rank reconstruction
of subspaces is a separate theorem obligation; these coordinates do not package
an assumed realization or equivalence.
-/
set_option autoImplicit false
set_option warningAsError true

namespace Applications.Matroid.FieldPlucker
open Coefficients
variable {k E : Type*} [Field k]

/-- The determinant of two labelled column vectors. -/
def minorTwo (v : E → k × k) (a b : E) : k := (v a).1 * (v b).2 - (v b).1 * (v a).2

@[simp] theorem minorTwo_self (v : E → k × k) (a : E) : minorTwo v a a = 0 := by
  simp [minorTwo]

 theorem minorTwo_swap (v : E → k × k) (a b : E) : minorTwo v b a = - minorTwo v a b := by
  simp [minorTwo, neg_sub]

/-- A nonzero two-by-two minor supplies the nonzero coordinate witness. -/
noncomputable def rankTwo (v : E → k × k) (hv : ∃ a b, minorTwo v a b ≠ 0) :
    PluckerCoordinates k E 2 where
  toFun x := minorTwo v (x 0) (x 1)
  nonzero := by
    obtain ⟨a,b,hab⟩ := hv
    exact ⟨![a,b],hab⟩
  repeated x i j hij hx := by
    fin_cases i <;> fin_cases j <;> simp_all
  swap x i j hij := by
    fin_cases i <;> fin_cases j <;>
      simp_all [minorTwo, field_epsilon, neg_sub]

/-- The full rank-two relation follows from determinant arithmetic. -/
theorem rankTwo_strong (v : E → k × k) (hv : ∃ a b, minorTwo v a b ≠ 0) :
    (rankTwo v hv).Strong := by
  intro x y
  simp [NullFamily, PluckerCoordinates.relationTerms, rankTwo,
    Fin.univ_val_map, List.ofFn_succ, field_epsilon, minorTwo]
  ring
end Applications.Matroid.FieldPlucker
