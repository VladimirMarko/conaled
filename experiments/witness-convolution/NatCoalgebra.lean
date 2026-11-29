import Applications.Convolution.Decomposition
import Examples.WitnessConvolution
import Mathlib.RingTheory.Coalgebra.Convolution

/-! Isolated comparison probe for #686. This is not an adopted library adapter. -/

noncomputable section

namespace AlternativesProbe

open Convolution
open scoped BigOperators TensorProduct

universe u v r

variable {M : Type u} (D : Decomposition.{u, v} M)

abbrev Free (M : Type u) := M →₀ ℕ

def comul : Free M →ₗ[ℕ] Free M ⊗[ℕ] Free M :=
  Finsupp.lift _ ℕ M fun x =>
    ∑ d : D.Witness x, Finsupp.single (D.left d) 1 ⊗ₜ[ℕ] Finsupp.single (D.right d) 1

@[simp] theorem comul_single (x : M) :
    comul D (Finsupp.single x 1) =
      ∑ d : D.Witness x,
        Finsupp.single (D.left d) 1 ⊗ₜ[ℕ] Finsupp.single (D.right d) 1 := by
  simp [comul]

def counit (U : D.UnitData) : Free M →ₗ[ℕ] ℕ :=
  Finsupp.lift _ ℕ M U.coeff

@[simp] theorem counit_single (U : D.UnitData) (x : M) :
    counit D U (Finsupp.single x 1) = U.coeff x := by
  simp [counit]

@[instance_reducible] def coalgebraStruct (U : D.UnitData) : CoalgebraStruct ℕ (Free M) where
  comul := comul D
  counit := counit D U

set_option backward.isDefEq.respectTransparency false in
theorem comul_coassoc (a : D.Reassociation) :
    (TensorProduct.assoc ℕ (Free M) (Free M) (Free M)).toLinearMap ∘ₗ
        (comul D).rTensor (Free M) ∘ₗ comul D =
      (comul D).lTensor (Free M) ∘ₗ comul D := by
  apply (Finsupp.lift _ ℕ M).symm.injective
  funext x
  simp only [Finsupp.lift_symm_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    comul_single, map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
    TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.assoc_tmul]
  rw [← Fintype.sum_sigma', ← Fintype.sum_sigma']
  apply Fintype.sum_equiv (a.equiv x)
  intro d
  have h := a.factors x d
  simp only [Decomposition.leftFactors, Decomposition.rightFactors, Prod.mk.injEq] at h
  rw [h.1, h.2.1, h.2.2]

set_option backward.isDefEq.respectTransparency false in
theorem counit_left (U : D.UnitData) :
    (counit D U).rTensor (Free M) ∘ₗ comul D =
      TensorProduct.mk ℕ ℕ (Free M) 1 := by
  classical
  apply (Finsupp.lift _ ℕ M).symm.injective
  funext x
  simp only [Finsupp.lift_symm_apply, LinearMap.comp_apply, comul_single,
    map_sum, LinearMap.rTensor_tmul, counit_single, TensorProduct.mk_apply]
  rw [Finset.sum_eq_single (U.left x)]
  · simp [Decomposition.UnitData.coeff, U.left_isUnit, U.left_factor]
  · intro d _ hd
    have hn : ¬ U.isUnit (D.left d) := fun h => hd (U.left_unique x d h)
    simp [Decomposition.UnitData.coeff, hn]
  · simp

set_option backward.isDefEq.respectTransparency false in
theorem counit_right (U : D.UnitData) :
    (counit D U).lTensor (Free M) ∘ₗ comul D =
      (TensorProduct.mk ℕ (Free M) ℕ).flip 1 := by
  classical
  apply (Finsupp.lift _ ℕ M).symm.injective
  funext x
  simp only [Finsupp.lift_symm_apply, LinearMap.comp_apply, comul_single,
    map_sum, LinearMap.lTensor_tmul, counit_single, LinearMap.flip_apply,
    TensorProduct.mk_apply]
  rw [Finset.sum_eq_single (U.right x)]
  · simp [Decomposition.UnitData.coeff, U.right_isUnit, U.right_factor]
  · intro d _ hd
    have hn : ¬ U.isUnit (D.right d) := fun h => hd (U.right_unique x d h)
    simp [Decomposition.UnitData.coeff, hn]
  · simp

@[instance_reducible] def coalgebra (a : D.Reassociation) (U : D.UnitData) :
    Coalgebra ℕ (Free M) where
  __ := coalgebraStruct D U
  coassoc := comul_coassoc D a
  rTensor_counit_comp_comul := counit_left D U
  lTensor_counit_comp_comul := counit_right D U

def repr (U : D.UnitData) (x : M) :
    letI := coalgebraStruct D U
    Coalgebra.Repr ℕ (Finsupp.single x 1 : Free M) (D.Witness x) :=
  letI := coalgebraStruct D U
  { index := Finset.univ
    left := fun d => Finsupp.single (D.left d) 1
    right := fun d => Finsupp.single (D.right d) 1
    eq := (comul_single D x).symm }

variable {R : Type r} [Semiring R]

theorem convolution_eq (U : D.UnitData) (f g : M → R) (x : M) :
    letI := coalgebraStruct D U
    (WithConv.toConv (Finsupp.lift R ℕ M f) *
      WithConv.toConv (Finsupp.lift R ℕ M g)) (Finsupp.single x 1) =
        D.convolution f g x := by
  let := coalgebraStruct D U
  simpa [repr, Decomposition.convolution] using
    (repr D U x).convMul_apply
      (WithConv.toConv (Finsupp.lift R ℕ M f))
      (WithConv.toConv (Finsupp.lift R ℕ M g))

@[instance_reducible] def inheritedSemiring (a : D.Reassociation) (U : D.UnitData) :
    letI := coalgebra D a U
    letI := coalgebraStruct D U
    Semiring (WithConv (Free M →ₗ[ℕ] R)) :=
  letI := coalgebra D a U
  letI := coalgebraStruct D U
  LinearMap.convSemiring

example : Algebra ℕ R := inferInstance

example :
    letI := coalgebra (Shuffle.decomposition Unit) (Shuffle.reassociation Unit) (Shuffle.units Unit)
    letI := coalgebraStruct (Shuffle.decomposition Unit) (Shuffle.units Unit)
    Semiring (WithConv (Free (List Unit) →ₗ[ℕ] Examples.WitnessConvolution.Mat)) :=
  inheritedSemiring (Shuffle.decomposition Unit) (Shuffle.reassociation Unit) (Shuffle.units Unit)

open Examples.WitnessConvolution in
theorem matrix_coefficient :
    ((inheritedSemiring (R := Mat) (Shuffle.decomposition Unit)
        (Shuffle.reassociation Unit) (Shuffle.units Unit)).mul
      (WithConv.toConv (Finsupp.lift Mat ℕ (List Unit) (delta [()] upper)))
      (WithConv.toConv (Finsupp.lift Mat ℕ (List Unit) (delta [()] lower))))
        (Finsupp.single [(), ()] 1) 0 0 = 2 := by
  calc
    _ = Shuffle.convolution (delta [()] upper) (delta [()] lower) [(), ()] 0 0 :=
      congrArg (fun m : Mat => m 0 0)
        (convolution_eq (Shuffle.decomposition Unit) (Shuffle.units Unit)
          (delta [()] upper) (delta [()] lower) [(), ()])
    _ = 2 := by decide

open Examples.WitnessConvolution in
theorem reversed_matrix_coefficient :
    ((inheritedSemiring (R := Mat) (Shuffle.decomposition Unit)
        (Shuffle.reassociation Unit) (Shuffle.units Unit)).mul
      (WithConv.toConv (Finsupp.lift Mat ℕ (List Unit) (delta [()] lower)))
      (WithConv.toConv (Finsupp.lift Mat ℕ (List Unit) (delta [()] upper))))
        (Finsupp.single [(), ()] 1) 0 0 = 0 := by
  calc
    _ = Shuffle.convolution (delta [()] lower) (delta [()] upper) [(), ()] 0 0 :=
      congrArg (fun m : Mat => m 0 0)
        (convolution_eq (Shuffle.decomposition Unit) (Shuffle.units Unit)
          (delta [()] lower) (delta [()] upper) [(), ()])
    _ = 0 := by decide

#check @coalgebra
#check @convolution_eq
#check @inheritedSemiring
#print axioms coalgebra
#print axioms convolution_eq
#print axioms matrix_coefficient
#print axioms reversed_matrix_coefficient

end AlternativesProbe
