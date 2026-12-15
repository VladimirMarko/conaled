import Applications.AD.RepeatedSensitivity

/-! A mixed product uses distinct positions. Squaring one coordinate
forces a repeated visit at second order. -/
namespace Examples.RepeatedSensitivity
open Applications.AD Applications.AD.RepeatedSensitivity HoleSensitivity
open Applications.Parallel
noncomputable section

private def mul {I : Type} (i j : I) (x : I → ℝ) := x i * x j

private theorem second_mul {I : Type} [Fintype I] (i j : I) (x v u : I → ℝ) :
    SecondOrder.second (mul i j) x v u = v i * u j + v j * u i := by
  let p : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let q : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have e : fderiv ℝ (mul i j) = fun y => y i • q + y j • p := by
    funext y
    exact (p.hasFDerivAt.mul q.hasFDerivAt).fderiv
  have d := ((p.hasFDerivAt (x := x)).smul_const q).add
    ((q.hasFDerivAt (x := x)).smul_const p)
  unfold SecondOrder.second
  rw [e]
  erw [d.fderiv]
  rfl

private theorem response {I : Type} [Fintype I] (i j : I) (x : I → ℝ)
    (v : Fin 2 → I → ℝ) (w : Fin 2 → I) :
    term (iteratedFDeriv ℝ 2 (mul i j) x) v w =
      let z := fun a => injection (w a) (v a (w a))
      z 0 i * z 1 j + z 0 j * z 1 i := by
  unfold term
  rw [iteratedFDeriv_two_apply]
  exact second_mul i j x _ _

private theorem mixed (x : Bool → ℝ) :
    ∀ v, iteratedFDeriv ℝ 2 (mul false true) x v =
      ∑ w : Fin 2 ↪ Bool, term (iteratedFDeriv ℝ 2 (mul false true) x) v w := by
  apply (distinct_iff _).mpr
  intro v w h
  have e : w 0 = w 1 := by
    by_contra hn
    apply h
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hn,Ne.symm hn]
  rw [response]
  cases b : w 1 <;> simp [e,b,injection]

private theorem mixed_value (x : Bool → ℝ) :
    term (iteratedFDeriv ℝ 2 (mul false true) x) (fun _ _ => 1) ![false,true] = 1 := by
  rw [response]
  simp [injection]

private theorem square (x : Unit → ℝ) :
    iteratedFDeriv ℝ 2 (mul () ()) x (fun _ _ => 1) = 2 ∧
    ¬ (∀ v, iteratedFDeriv ℝ 2 (mul () ()) x v =
      ∑ w : Fin 2 ↪ Unit, term (iteratedFDeriv ℝ 2 (mul () ()) x) v w) := by
  constructor
  · rw [iteratedFDeriv_two_apply]
    exact (second_mul () () x _ _).trans (by norm_num)
  · rw [distinct_iff]
    intro h
    have e := h (fun _ _ => 1) (fun _ => ()) (fun hi =>
      (show (0 : Fin 2) ≠ 1 by decide) (hi rfl))
    rw [response] at e
    norm_num [injection] at e

private theorem no_directions (f : (Empty → ℝ) → ℝ) (x : Empty → ℝ) :
    iteratedFDeriv ℝ 0 f x Fin.elim0 = f x :=
  iteratedFDeriv_zero_apply _

end
end Examples.RepeatedSensitivity
