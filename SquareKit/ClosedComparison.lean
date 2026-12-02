import SquareKit.ExceptionalInternalHom
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.Closed.Functor

set_option autoImplicit false
open CategoryTheory MonoidalCategory
open scoped CategoryTheory.TwoSquare
namespace CategoryTheory.ExceptionalInternalHom
universe v v' v'' u u' u''
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
 [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]
 [MonoidalCategory D] [SymmetricCategory D] [MonoidalClosed D]

/-- Tensor comparison natural in the test and coefficient objects. -/
structure TensorComparison (F : C ⥤ D) where
  square (A : C) : TwoSquare F (tensorRight A) (tensorRight (F.obj A)) F
  naturality {A A' : C} (a : A ⟶ A') (T : C) :
    (F.obj T ◁ F.map a) ≫ (square A').app T =
      (square A).app T ≫ F.map (T ◁ a)

omit [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]
  [MonoidalCategory D] [SymmetricCategory D] [MonoidalClosed D] in
private theorem mate_ofNatIsoLeft
    {L R : C ⥤ C} {L' R' : D ⥤ D} (a : L ⊣ R) (b : L' ⊣ R')
    {K : C ⥤ C} {K' : D ⥤ D} (i : L ≅ K) (j : L' ≅ K')
    (F : C ⥤ D) (t : TwoSquare F K K' F) :
    mateEquiv (a.ofNatIsoLeft i) (b.ofNatIsoLeft j) t =
      mateEquiv a b (Functor.whiskerLeft F j.hom ≫ t ≫ Functor.whiskerRight i.inv F) := by
  ext B
  simp [mateEquiv, Adjunction.ofNatIsoLeft, Category.assoc]

/-- Changing the coefficient under right transposition is the native precomposition map. -/
theorem right_conjugate_pre {A A' : C} (a : A' ⟶ A) :
    conjugateEquiv (rightAdj A) (rightAdj A') ((curriedTensor C).flip.map a) =
      MonoidalClosed.pre a := by
  ext B
  apply ((rightAdj A').homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit, conjugateEquiv_counit]
  simp only [rightAdj, Adjunction.homEquiv_ofNatIsoLeft_symm_apply,
    BraidedCategory.tensorLeftIsoTensorRight_inv_app]
  change (((ihom A).obj B) ◁ a) ≫
      ((β_ A ((ihom A).obj B)).inv ≫ (ihom.ev A).app B) =
    (β_ A' ((ihom A).obj B)).inv ≫ MonoidalClosed.uncurry ((MonoidalClosed.pre a).app B)
  rw [MonoidalClosed.uncurry_pre, ← Category.assoc, ← Category.assoc,
    BraidedCategory.braiding_inv_naturality_right]

namespace TensorComparison
variable {F : C ⥤ D}
/-- Native monoidal multiplication supplies both naturality laws. -/
def ofMonoidal (F : C ⥤ D) [F.LaxMonoidal] : TensorComparison F where
  square A :=
    { app := fun T => Functor.LaxMonoidal.μ F T A
      naturality := fun _ _ f => Functor.LaxMonoidal.μ_natural_left F f A }
  naturality a T := Functor.LaxMonoidal.μ_natural_right F T a

/-- The closed comparison uses right-tensor transposition. -/
noncomputable def closed (μ : TensorComparison F) (A : C) :
    TwoSquare (ihom A) F F (ihom (F.obj A)) :=
  mateEquiv (rightAdj A) (rightAdj (F.obj A)) (μ.square A)

/-- Evaluation compatibility is derived from the mates correspondence. -/
theorem closed_evaluation (μ : TensorComparison F) (A B : C) :
    ((closed μ A).app B ▷ F.obj A) ≫ (rightAdj (F.obj A)).counit.app (F.obj B) =
      (μ.square A).app ((ihom A).obj B) ≫ F.map ((rightAdj A).counit.app B) :=
  mateEquiv_counit (rightAdj A) (rightAdj (F.obj A)) (μ.square A) B
/-- A map into the interpreted coefficient acts contravariantly after the closed comparison. -/
theorem closed_pre (μ : TensorComparison F) (A : C) {A' : D} (a : A' ⟶ F.obj A) :
    mateEquiv (rightAdj A) (rightAdj A')
        ((μ.square A).whiskerRight ((curriedTensor D).flip.map a)) =
      (closed μ A).whiskerBottom (MonoidalClosed.pre a) := by
  rw [mateEquiv_conjugateEquiv_vcomp, right_conjugate_pre]
  rfl

/-- The canonical closed comparison is contravariantly natural in its coefficient. -/
theorem closed_naturality (μ : TensorComparison F) {A A' : C} (a : A' ⟶ A) :
    (closed μ A).whiskerBottom (MonoidalClosed.pre (F.map a)) =
      (closed μ A').whiskerTop (MonoidalClosed.pre a) := by
  rw [← closed_pre]
  rw [← right_conjugate_pre a]
  unfold closed
  rw [← conjugateEquiv_mateEquiv_vcomp]
  congr 1
  ext T
  exact μ.naturality a T
/-- Native multiplication viewed with the coefficient on the left. -/
def leftSquare (F : C ⥤ D) [F.LaxMonoidal] (A : C) :
    TwoSquare F (tensorLeft A) (tensorLeft (F.obj A)) F where
  app T := Functor.LaxMonoidal.μ F A T
  naturality _ _ f := Functor.LaxMonoidal.μ_natural_right F A f

/-- Symmetry identifies right-tensor transposition with the native left-tensor mate. -/
theorem closed_ofMonoidal (F : C ⥤ D) [F.LaxBraided] (A : C) :
    (ofMonoidal F).closed A =
      mateEquiv (ihom.adjunction A) (ihom.adjunction (F.obj A)) (leftSquare F A) := by
  unfold closed rightAdj
  rw [mate_ofNatIsoLeft]
  congr 1
  ext T
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    BraidedCategory.tensorLeftIsoTensorRight_hom_app,
    BraidedCategory.tensorLeftIsoTensorRight_inv_app, ofMonoidal, leftSquare]
  rw [← Functor.LaxBraided.braided_assoc, ← F.map_comp]
  simp

/-- The identity interpretation has the identity tensor square. -/
def identity : TensorComparison (𝟭 C) where
  square _ := { app := fun _ => 𝟙 _ }
  naturality _ _ := by simp

variable {E : Type u''} [Category.{v''} E]
  [MonoidalCategory E] [SymmetricCategory E] [MonoidalClosed E]
  {G : D ⥤ E}

/-- Tensor comparisons paste along interpretation functors. -/
def comp (μ : TensorComparison F) (ν : TensorComparison G) : TensorComparison (F ⋙ G) where
  square A := μ.square A ≫ₕ ν.square (F.obj A)
  naturality {A A'} a T := by
    dsimp [TwoSquare.hComp]
    simp only [Category.id_comp, Category.comp_id]
    change (G.obj (F.obj T) ◁ G.map (F.map a)) ≫
      ((ν.square (F.obj A')).app (F.obj T) ≫ G.map ((μ.square A').app T)) =
      ((ν.square (F.obj A)).app (F.obj T) ≫ G.map ((μ.square A).app T)) ≫ G.map (F.map (T ◁ a))
    rw [← Category.assoc, ν.naturality, Category.assoc, ← G.map_comp,
      μ.naturality, G.map_comp, Category.assoc]

/-- The closed comparison of a composite is the sequential comparison. -/
theorem closed_comp (μ : TensorComparison F) (ν : TensorComparison G) (A B : C) :
    ((μ.comp ν).closed A).app B =
      G.map ((μ.closed A).app B) ≫ (ν.closed (F.obj A)).app (F.obj B) := by
  have h := congr_app (mateEquiv_vcomp (rightAdj A) (rightAdj (F.obj A))
    (rightAdj (G.obj (F.obj A))) (μ.square A) (ν.square (F.obj A))) B
  simpa only [closed, comp, TwoSquare.vComp_app, Functor.comp_obj] using h

/-- The identity closed comparison fixes every arrow. -/
theorem closed_identity (A B : C) :
    (identity.closed A).app B = 𝟙 ((ihom A).obj B) := by
  simp [closed, identity, mateEquiv]
end TensorComparison
end CategoryTheory.ExceptionalInternalHom

namespace CategoryTheory.ExceptionalInternalHom.TensorComparison
open CartesianMonoidalCategory
universe v u u'
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v} D]
 [CartesianMonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]
 [CartesianMonoidalCategory D] [SymmetricCategory D] [MonoidalClosed D]

/-- The general tensor mate recovers Mathlib's Cartesian exponential comparison. -/
theorem closed_eq_expComparison (F : C ⥤ D) [F.Braided] (A : C) :
    (ofMonoidal F).closed A = expComparison F A := by
  rw [closed_ofMonoidal]
  unfold expComparison
  congr 1
  ext B
  simp only [leftSquare, prodComparisonNatIso_inv, NatIso.isIso_inv_app]
  rw [Functor.Monoidal.μ_of_cartesianMonoidalCategory]
  apply (cancel_mono (prodComparison F A B)).mp
  simpa only [prodComparisonNatTrans_app, prodComparisonIso_hom, IsIso.inv_hom_id] using
    (prodComparisonIso F A B).inv_hom_id
end CategoryTheory.ExceptionalInternalHom.TensorComparison

/-! Experimental operation comparison for Cartesian closed functors, using
Mathlib's canonical exponential comparison (the mate of product comparison). -/
noncomputable section
namespace SquareKit.ClosedComparison
open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory
universe u u' v
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v} D]
variable [CartesianMonoidalCategory C] [CartesianMonoidalCategory D]
variable [MonoidalClosed C] [MonoidalClosed D]
variable (F : C ⥤ D) [Limits.PreservesLimitsOfShape (Discrete Limits.WalkingPair) F]

/-- Currying commutes with the canonical exponential comparison. -/
theorem curry_compare {A X B : C} (f : A ⊗ X ⟶ B) :
    F.map (curry f) ≫ (expComparison F A).app B =
      curry (inv (prodComparison F A X) ≫ F.map f) := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_expComparison, uncurry_curry]
  rw [← Category.assoc, ← prodComparison_inv_natural_whiskerLeft]
  rw [Category.assoc, ← F.map_comp, ← uncurry_eq, uncurry_curry]

end SquareKit.ClosedComparison
