import Applications.Convolution.ShufflePositions
import Applications.AD.Jets
import Mathlib.LinearAlgebra.Matrix.Notation

/-! The polynomial derivative product is length-dependent shuffle convolution.
Repeated positions retain their multiplicity, and matrix coefficients retain factor order. -/

namespace Examples.ShuffleJets
open scoped BigOperators
open Convolution.Shuffle Applications.AD.Jets

/-- All polynomial derivative orders are recovered from actual shuffle witnesses. -/
theorem jet_mul_shuffle {α : Type*} (p q : Poly) (w : List α) (x : ℝ) :
    jet (p * q) w.length x =
      convolution (fun u => jet p u.length x) (fun u => jet q u.length x) w := by
  rw [convolution_length (fun k => jet p k x) (fun k => jet q k x)]
  exact jet_leibniz p q w.length x

/-- The existing represented product agrees with shuffle at every requested order. -/
theorem towerMulSquare_shuffle (p q : Poly) (n : ℕ) (x : ℝ) :
    towerRep.decode (towerMulSquare.impl (p, q)) n x =
      convolution (fun u => jet p u.length x) (fun u => jet q u.length x)
        (List.replicate n ()) := by
  change jet (p * q) n x = _
  simpa only [List.length_replicate] using
    jet_mul_shuffle p q (List.replicate n ()) x

/-- The shuffled coefficients remain analytic derivatives, not normalized Taylor coefficients. -/
theorem iteratedDeriv_mul_shuffle (p q : Poly) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun y => (p * q).eval y) x =
      convolution (fun u => iteratedDeriv u.length (fun y => p.eval y) x)
        (fun u => iteratedDeriv u.length (fun y => q.eval y) x) (List.replicate n ()) := by
  simpa only [List.length_replicate, jet_correct] using
    jet_mul_shuffle p q (List.replicate n ()) x

/-- The zero-order shuffle is the ordinary value product. -/
example (p q : Poly) (x : ℝ) :
    jet (p * q) 0 x = jet p 0 x * jet q 0 x := by
  simpa using jet_mul_shuffle p q ([] : List Unit) x

/-- Equal letters at different positions are distinct right-factor choices. -/
example : coloringSubsetEquiv [(), ()] (true, false, PUnit.unit) ≠
    coloringSubsetEquiv [(), ()] (false, true, PUnit.unit) := by
  intro h
  have bad := (coloringSubsetEquiv [(), ()]).injective h
  have := congrArg Prod.fst bad
  contradiction

/-- Keeping only distinct pairs of factor words would count this contribution once. -/
theorem repeated_letter_multiplicity :
    convolution (fun u : List Unit => if u.length = 1 then (1 : ℕ) else 0)
      (fun u => if u.length = 1 then 1 else 0) [(), ()] = 2 := by
  rw [convolution_length (fun n => if n = 1 then (1 : ℕ) else 0)
    (fun n => if n = 1 then 1 else 0)]
  norm_num [Finset.sum_range_succ]

example : convolution (fun u : List Unit => if u.length = 1 then (1 : ℕ) else 0)
    (fun u => if u.length = 1 then 1 else 0) [(), ()] ≠ 1 := by
  rw [repeated_letter_multiplicity]
  decide

private def upper : Matrix (Fin 2) (Fin 2) ℕ := !![0, 1; 0, 0]
private def lower : Matrix (Fin 2) (Fin 2) ℕ := !![0, 0; 1, 0]

/-- A noncommutative coefficient specialization exercises the all-length bridge. -/
example (w : List Unit) :
    convolution (fun _ => upper) (fun _ => lower) w =
      ∑ k ∈ Finset.range (w.length + 1),
        (w.length.choose k : Matrix (Fin 2) (Fin 2) ℕ) * (upper * lower) :=
  convolution_length (fun _ => upper) (fun _ => lower) w

/-- Reversing factors changes a concrete matrix observation. -/
example : convolution (fun _ : List Unit => upper) (fun _ => lower) [()] ≠
    convolution (fun _ => lower) (fun _ => upper) [()] := by
  intro h
  have hh := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℕ => m 0 0) h
  norm_num [convolution_cons, convolution_nil, upper, lower, Matrix.mul_apply,
    Fin.sum_univ_two] at hh

end Examples.ShuffleJets
