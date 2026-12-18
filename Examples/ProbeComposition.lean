import Applications.Orbifolds.ProbeTangent
import Examples.MixedQuotient
import SquareKit.SmoothOpenArcs

/-! Test both brackets and the mixed coefficient that would be lost on axes. -/
noncomputable section
namespace Examples.ProbeComposition
open CategoryTheory SquareKit SheafRelation SheafFunction ProbeComposition
open SmoothOpenSite SmoothAlgebra Orbifolds.ProbeTangent Orbifolds.MixedProbe
open SmoothOpenArcs EuclideanOpen
attribute [local instance] DualExtension.smoothStructure
local notation "D" => PresentationGeometry.infinitesimal SmoothOpenSite.topology
variable {X Y F : Sheaf SmoothOpenSite.topology Type}

example (h : X ⟶ exponential D (exponential D (exponential D F))) :
    pair (product D D) D F X (curry (pair D D F _ (uncurry h))) =
      curry (change (nest D D D).hom X ≫
        uncurry (pair D (product D D) F X (pair D D (exponential D F) X h))) :=
  associative h

def chartData (U : Domain) (h : X ⟶ exponential (product D D) (embedding.obj U)) :=
  parameterCoefficients U (product D X) ((nest D D X).inv ≫ uncurry h)

example (U : Domain) (h : X ⟶ exponential D (exponential D (embedding.obj U))) (f : Y ⟶ X) :
    chartData U (f ≫ pair D D _ X h) =
      parameterMap D f ≫ parameterCoefficients U (product D X) (uncurry (uncurry h)) := by
  rw [← parameter,chartData]
  simp only [pair,Equiv.coe_fn_mk,beta,Iso.inv_hom_id_assoc,SquareKit.DiscreteSheaf.uncurry_parameter]
  exact parameterCoefficients_natural U _ _

open Examples.MixedQuotient

example (f : Y ⟶ X) :
    SheafActionQuotient.restriction f ⋙ (grouped silent Y).functor =
      (grouped silent X).functor ⋙ SheafActionQuotient.restriction
        (parameterMap (product D D) f) := grouped_parameter _ _

example : (first + second) * (first + second) = mixed 2 := by
  apply TrivSqZeroExt.ext
  · change (DualNumber.eps + 0 : DualNumber ℝ) * (DualNumber.eps + 0) = 0
    rw [add_zero]
    exact TrivSqZeroExt.inr_mul_inr (R := ℝ) (1 : ℝ) 1
  · apply TrivSqZeroExt.ext
    · change ((DualNumber.eps + 0 : DualNumber ℝ) * (0 + 1) + (0+1) * (DualNumber.eps + 0)).fst = 0
      simp only [add_zero,zero_add,mul_one,one_mul,TrivSqZeroExt.fst_add,DualNumber.eps,TrivSqZeroExt.fst_inr]
    · rw [mixed_mul]
      change ((0:ℝ) + 0)*(0+0) + (0+1)*(1+0) + ((0+1)*(1+0) + (0+0)*(0+0)) = 2
      norm_num

example : Orbifolds.ProbeTangent.flip (first + second) = first + second := by
  rw [flip_apply]
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;>
    simp only [first,second,DualNumber.eps, TrivSqZeroExt.fst_add,TrivSqZeroExt.snd_add,
      TrivSqZeroExt.fst_inl,TrivSqZeroExt.snd_inl,TrivSqZeroExt.fst_inr,
      TrivSqZeroExt.snd_inr,
      TrivSqZeroExt.fst_one,zero_add,add_zero] <;> rfl

example (x u : ℝ) : forget (vertical (⟨x,u⟩ : DualNumber ℝ)) =
    forget (vertical (⟨x,0⟩ : DualNumber ℝ)) := by
  erw [vertical_apply, vertical_apply]
  rfl

example (f : Operation n) (z : Fin n → W) :
    Orbifolds.ProbeTangent.flip (augmentation.eval z f) =
      augmentation.eval (Orbifolds.ProbeTangent.flip ∘ z) f := by
  simp only [augmentation.agrees]
  exact (Orbifolds.ProbeTangent.flip (R := ℝ)).map_act _ _

example (f : Operation n) (x v : Fin n → ℝ) :
    DualExtension.operation f (fun i => (velocity (x i) (v i + v i)).val) =
      (velocity (act f x) (differential f x v + differential f x v)).val :=
  TrivSqZeroExt.ext rfl (additive f x v v)

open SmoothPresentationSite SmoothGeometricKL

private abbrev dualChart := SmoothGeometricKL.dualRepresentable (J := SmoothOpenSite.topology)

def double (A : Code) : product (product D D) (rep A) ≅ rep (dual (dual A)) :=
  nest D D (rep A) ≪≫
    (show product D (product D (rep A)) ≅ product D (rep (dual A)) from
      (SquareKit.DiscreteSheaf.parameterFunctor D).mapIso (dualChart A)) ≪≫ dualChart _

theorem double_parameter {A B : Code} (f : A ⟶ B) :
    parameterMap (product D D) (representableMap f) ≫ (double A).hom =
      (double B).hom ≫ representableMap (dualMap (dualMap f)) := by
  simp only [double,DiscreteSheaf.parameterFunctor,Functor.mapIso,
    Iso.trans_hom,Category.assoc,← dualRepresentable_parameter]
  change (nest D D (rep B)).hom ≫ parameterMap D
    (parameterMap D (representableMap f) ≫ (dualChart A).hom) ≫
    (dualChart (dual A)).hom = _
  rw [dualRepresentable_parameter]
  rfl

example (A B : Code) (h : X ⟶ exponential (rep B) (exponential (rep A) F)) :
    (combine A B).symm (combine A B h) = h := Equiv.symm_apply_apply _ _

example (A B : Code) (h : X ⟶ exponential (rep B) (exponential (rep A) F)) (f : Y ⟶ X) :
    combine A B (f ≫ h) = f ≫ combine A B h := combine_parameter A B f h

example (x u : ℝ) :
    Orbifolds.ProbeTangent.flip (vertical (velocity x u).val) = vertical (velocity x u).val :=
  fixed _

example (f : Operation n) (x : Fin n → ℝ) :
    DualExtension.operation f (fun i => (velocity (x i) 0).val) =
      (velocity (act f x) 0).val := by
  simp only [zero_fibre]
  exact (DualExtension.inclusion.map_act _ _).symm

example (z : DualNumber W) :
    Orbifolds.ProbeTangent.flip (Orbifolds.MixedTransport.dual Orbifolds.ProbeTangent.flip
      (Orbifolds.ProbeTangent.flip z)) =
      Orbifolds.MixedTransport.dual Orbifolds.ProbeTangent.flip (Orbifolds.ProbeTangent.flip
        (Orbifolds.MixedTransport.dual Orbifolds.ProbeTangent.flip z)) := braid _

open TensorProduct
example (x : DualNumber ℝ) :
    dualTensor (DualNumber ℝ) (x ⊗ₜ[ℝ] 1) = TrivSqZeroExt.inl x := base x

example : dualTensor (DualNumber ℝ) (DualNumber.eps ⊗ₜ[ℝ] DualNumber.eps) =
    mixed 1 := epsilon _

example : dualTensor W ((dualTensor (DualNumber ℝ)
    (DualNumber.eps ⊗ₜ[ℝ] DualNumber.eps)) ⊗ₜ[ℝ] DualNumber.eps) =
    TrivSqZeroExt.inr (mixed 1) := by
  exact (epsilon _).trans (congrArg TrivSqZeroExt.inr (epsilon _))

example (f : Operation n) (z : Fin n → DualNumber ℝ) :
    vertical (DualExtension.operation f z) = DualExtension.operation f (vertical ∘ z) :=
  (vertical (R := ℝ)).map_act _ _

end Examples.ProbeComposition
