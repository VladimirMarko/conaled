import SquareKit.WeilTensor
import Examples.WeilProbes

/-! Both injections survive the comparison. The top nilpotent can
be detected by fixing just the parameter, leaving the probe untouched. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace Examples.WeilTensor
open CategoryTheory SquareKit SmoothAlgebra SmoothPresentationSite EuclideanOpen
open Orbifolds.WeilFifteen Examples.WeilProbes SquareKit.WeilTensor
open TensorProduct

variable (U : Domain)

/-- Even the right injection collapses on the empty parameter. -/
example (h : IsEmpty (Points U)) (B : Code) :
    Subsingleton (Carrier (SumCode.sum (code U) B)) := by
  have zero : (0 : Carrier (code U)) = 1 := by
    apply (Localization.toOpen_bijective U.defining).injective
    exact OpenFunctions.ext fun a => (h.false a).elim
  let u := (SumCode.inl (code U) B).toAlgHom
  exact subsingleton_of_zero_eq_one ((map_zero u).symm.trans ((congrArg u zero).trans (map_one u)))

local instance : Module.Finite ℝ (WeilAlgebra ℝ) := Module.Finite.of_basis (basis ℝ)

example (x : Carrier (code U)) :
    (equivalence U fifteen fifteenCoordinates).symm
      (SumCode.inl (code U) fifteenCoordinates.presentation x) =
        x ⊗ₜ[ℝ] (1 : WeilAlgebra ℝ) :=
  (equivalence U fifteen fifteenCoordinates).symm_apply_eq.mpr (parameter U fifteen fifteenCoordinates x).symm

example (a : Points U) :
    equivalence U fifteen fifteenCoordinates (1 ⊗ₜ[ℝ] proj ℝ (term ℝ 0 6)) ≠ 0 := by
  rw [coefficient]
  let P := fifteenCoordinates.presentation
  let ev : Hom (Carrier (code U)) (Carrier P) :=
    DualExtension.realHom.comp ((Localization.realPoints U.defining).symm a)
  let k := SumCode.copair ev (Hom.ident : Hom (Carrier P) (Carrier P))
  intro h
  have hz := (congrArg k.toAlgHom h).trans (map_zero k.toAlgHom)
  let y := proj ℝ (term ℝ 0 6)
  have he : k.toAlgHom (SumCode.inr (code U) P (fifteenCoordinates.equiv.symm y)) =
      fifteenCoordinates.equiv.symm y :=
    congrArg (fun r : Hom (Carrier P) (Carrier P) => r (fifteenCoordinates.equiv.symm y))
      (SumCode.copair_right ev Hom.ident)
  exact sixth_ne_zero ℝ (fifteenCoordinates.equiv.symm.injective
    (he.symm.trans (hz.trans (map_zero fifteenCoordinates.equiv.symm).symm)))

end Examples.WeilTensor
