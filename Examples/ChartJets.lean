import SquareKit.SmoothChartJets

/-! Coordinate changes on open charts and an inverse on the punctured line. -/
noncomputable section
namespace Examples.ChartJets
open SquareKit SmoothAlgebra SmoothChartJets OpenFunctions Localization
attribute [local instance] DualExtension.smoothStructure
variable {n m k : ℕ} {q : freeAlgebra n} {r : freeAlgebra m} {s : freeAlgebra k}

theorem change (f : OpenMap q r) (x : locus q) (v : Fin n → ℝ) :
    Hom.comp ((dualPoints q).symm ⟨(x.val,v),x.property⟩) (Localization.pullback f) =
      (dualPoints r).symm
        ⟨((f x).val,fderiv ℝ f.representative x.val v),(f x).property⟩ := by
  rw [formal q x v,formal r (f x),transport]

theorem chain (f : OpenMap q r) (g : OpenMap r s) (x : locus q) (v : Fin n → ℝ) :
    fderiv ℝ (Map.comp g f).representative x.val v =
      fderiv ℝ g.representative (f x).val (fderiv ℝ f.representative x.val v) := by
  have h := (transport q (Map.comp g f) x v).symm
  rw [Localization.pullback_comp,Hom.comp_assoc,transport,transport] at h
  funext i
  have c := congrArg (fun a => Hom.toFun a (principalBase s (generator i))) h
  rw [coordinates,coordinates] at c
  exact congrArg TrivSqZeroExt.snd c

abbrev puncture := generator (n := 1) 0

theorem reciprocal (x : locus puncture) (v : Fin 1 → ℝ) :
    fderiv ℝ (extendZero (locus puncture) (fun y => (y.val 0)⁻¹)) x.val v =
      -(v 0) / (x.val 0)^2 := by
  have h := dual_inverse puncture ⟨(x.val,v),x.property⟩
  rw [formal puncture x v] at h
  have e : (toOpen puncture (inverse puncture)).val = fun y => (y.val 0)⁻¹ :=
    funext (toOpen_inverse puncture)
  have a : fderiv ℝ puncture.val x.val v = v 0 :=
    congrArg (fun L : (Fin 1 → ℝ) →L[ℝ] ℝ => L v) (hasFDerivAt_apply 0 x.val).fderiv
  rw [← e,← a]
  exact congrArg TrivSqZeroExt.snd h


def inversion : OpenMap puncture puncture where
  toFun x := ⟨fun _ => (x.val 0)⁻¹,inv_ne_zero x.property⟩
  smooth _ := by
    have e : (toOpen puncture (inverse puncture)).val = fun y => (y.val 0)⁻¹ :=
      funext (toOpen_inverse puncture)
    exact (show (fun y : locus puncture => (y.val 0)⁻¹) ∈ algebra (locus puncture)
      from e ▸ (toOpen puncture (inverse puncture)).property)

theorem inverse_speed (x : locus puncture) (v : Fin 1 → ℝ) :
    fderiv ℝ inversion.representative x.val v 0 = -(v 0) / (x.val 0)^2 := by
  have h := (inversion.smooth_representative.contDiffAt
    ((locus_open puncture).mem_nhds x.property)).differentiableAt (by simp)
  rw [fderiv_pi (differentiableAt_pi.mp h)]
  exact reciprocal x v

theorem cancel (x : locus puncture) (v : Fin 1 → ℝ) :
    Hom.comp ((dualPoints puncture).symm ⟨(x.val,v),x.property⟩)
        (Localization.pullback (Map.comp inversion inversion)) =
      (dualPoints puncture).symm ⟨(x.val,v),x.property⟩ := by
  rw [change,chain]
  apply congrArg (dualPoints puncture).symm
  apply Subtype.ext
  apply Prod.ext
  · funext i
    fin_cases i
    exact inv_inv _
  · funext i
    fin_cases i
    change fderiv ℝ inversion.representative (inversion x).val
      (fderiv ℝ inversion.representative x.val v) 0 = v 0
    rw [inverse_speed,inverse_speed]
    change -(-(v 0) / (x.val 0)^2) / ((x.val 0)⁻¹)^2 = v 0
    have hx : x.val 0 ≠ 0 := x.property
    field_simp

end Examples.ChartJets
