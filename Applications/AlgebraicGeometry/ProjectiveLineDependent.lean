import Applications.AlgebraicGeometry.ProjectiveLineLanguage
import SquareKit.SheafDisplayFamilyDescent

/-! Slice functions, projection Pi and display descent for the projective-line graph. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace OrdinaryProjectiveLine
open CategoryTheory Limits AlgebraicGeometry Opposite
open OrdinarySchemeSite SquareKit SheafRelation
universe u
variable (R : Type u) [CommRing R]

abbrev graphTotal : Ambient (base R) := product (represented R) (represented R)
abbrev graphProjection : graphTotal R ⟶ represented R := snd _ _
def graphDisplay : Over (represented R) := Over.mk (graphProjection R)
def identityDisplay : Over (represented R) := Over.mk (𝟙 _)

/-- Swap only the fiber coordinate, retaining the displayed base. -/
def fiberSwap : graphDisplay R ⟶ graphDisplay R :=
  Over.homMk (lift (fst _ _ ≫ representedSwap R) (snd _ _)) rfl

def diagonalSection : identityDisplay R ⟶ graphDisplay R :=
  Over.homMk (lift (𝟙 _) (𝟙 _)) rfl
def graphSection : identityDisplay R ⟶ graphDisplay R :=
  Over.homMk (sourceGraph R) (by rw [sourceGraph_eq]; rfl)

theorem diagonal_fiberSwap : diagonalSection R ≫ fiberSwap R = graphSection R := by
  apply Over.OverMorphism.ext
  rw [show (graphSection R).left = sourceGraph R from rfl, sourceGraph_eq]
  ext U x
  rfl

theorem fiberSwap_ne_id [Nontrivial R] : fiberSwap R ≠ 𝟙 _ := by
  intro h
  apply representedSwap_ne_id R
  have hh := congrArg (fun k : graphDisplay R ⟶ graphDisplay R =>
    (diagonalSection R).left ≫ k.left ≫ fst _ _) h
  exact hh

/-- Slice currying of the actual fiberwise swap. -/
def sliceInput : graphDisplay R ⨯ identityDisplay R ⟶ graphDisplay R :=
  Limits.prod.fst ≫ fiberSwap R
def sliceName : identityDisplay R ⟶
    SheafSliceFunction.exponential (represented R) (graphDisplay R) (graphDisplay R) :=
  SheafSliceFunction.curry (represented R) (sliceInput R)

theorem slice_uncurry : SheafSliceFunction.uncurry (represented R) (sliceName R) = sliceInput R :=
  SheafSliceFunction.beta _ _

/-- Evaluation at the diagonal recovers the independently interpreted graph. -/
theorem slice_diagonal_evaluation :
    Limits.prod.lift (diagonalSection R) (sliceName R) ≫
      SheafSliceFunction.evaluation (represented R) (graphDisplay R) (graphDisplay R) = graphSection R := by
  have h := SheafSliceFunction.evaluation_curry (represented R) (sliceInput R)
  have he : Limits.prod.lift (diagonalSection R) (sliceName R) =
      Limits.prod.lift (diagonalSection R) (𝟙 (identityDisplay R)) ≫
        Limits.prod.map (𝟙 (graphDisplay R)) (sliceName R) := by simp
  rw [he, Category.assoc, sliceName, h, sliceInput, ← Category.assoc, Limits.prod.lift_fst, diagonal_fiberSwap]

/-- A nontrivial section of the constant family over the total display. -/
def piFamily : Over (graphTotal R) := Over.mk (snd (represented R) (graphTotal R))
def piSection : (Over.pullback (graphProjection R)).obj (identityDisplay R) ⟶ piFamily R :=
  Over.homMk (lift
    (pullback.snd (𝟙 (represented R)) (graphProjection R) ≫ fst _ _ ≫ representedSwap R)
    (pullback.snd (𝟙 (represented R)) (graphProjection R))) rfl

def piParameterIso : ((Over.pullback (graphProjection R)).obj (identityDisplay R)).left ≅ graphTotal R :=
  asIso (pullback.snd (𝟙 (represented R)) (graphProjection R))

/-- Under the actual pullback comparison, the section is (y,x) ↦ (σ(y),(y,x)). -/
theorem piSection_value : (piParameterIso R).inv ≫ (piSection R).left =
    lift (fst (represented R) (represented R) ≫ representedSwap R) (𝟙 (graphTotal R)) := by
  apply (cancel_epi (piParameterIso R).hom).mp
  simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  ext U x
  rfl

def piName : identityDisplay R ⟶ (SheafDependentProduct.pi (graphProjection R)).obj (piFamily R) :=
  SheafDependentProduct.curry (graphProjection R) (piSection R)

theorem pi_evaluation :
    (Over.pullback (graphProjection R)).map (piName R) ≫
      SheafDependentProduct.evaluation (graphProjection R) (piFamily R) = piSection R := by
  rw [← SheafDependentProduct.uncurry_evaluation, piName, SheafDependentProduct.beta]

/-- The comparison uses this named family and its actual section. -/
theorem pi_projection_comparison :
    piName R ≫ (SheafDependentProduct.projectionComparison (represented R) (represented R)).hom.app (piFamily R) =
      (SheafProjectionProduct.adjunction (represented R) (represented R)).homEquiv _ _ (piSection R) :=
  SheafDependentProduct.projection_curry _ _ _

theorem pi_projection_evaluation :
    (Over.pullback (graphProjection R)).map
      ((SheafDependentProduct.projectionComparison (represented R) (represented R)).hom.app (piFamily R)) ≫
      (SheafProjectionProduct.adjunction (represented R) (represented R)).counit.app (piFamily R) =
      SheafDependentProduct.evaluation (graphProjection R) (piFamily R) :=
  SheafDependentProduct.projection_evaluation _ _ _

section Restriction
variable {U : Ambient (base R)} (c : U ⟶ represented R)
abbrev restrictedTotal := pullback (graphProjection R) c
abbrev restrictedProjection : restrictedTotal R c ⟶ U := pullback.snd _ _
abbrev restrictedComparison : restrictedTotal R c ⟶ graphTotal R := pullback.fst _ _

theorem projection_pullback : IsPullback (restrictedProjection R c) (restrictedComparison R c) c (graphProjection R) :=
  (IsPullback.of_hasPullback (graphProjection R) c).flip

/-- The chosen pullback still has the expected pair sections. -/
def restrictedTotalIso : restrictedTotal R c ≅ product (represented R) U :=
  SheafFamily.constantIso (represented R) c

theorem restrictedTotalIso_projection : (restrictedTotalIso R c).hom ≫ snd _ _ = restrictedProjection R c :=
  SheafFamily.constantIso_display _ _
theorem restrictedTotalIso_value : (restrictedTotalIso R c).hom ≫ fst _ _ = restrictedComparison R c ≫ fst _ _ :=
  SheafFamily.constantIso_comparison _ _

def restrictedPiFamily : Over (restrictedTotal R c) := (Over.pullback (restrictedComparison R c)).obj (piFamily R)
def restrictedIdentity : Over U := (Over.pullback c).obj (identityDisplay R)
def restrictedPiSection : (Over.pullback (restrictedProjection R c)).obj (restrictedIdentity R c) ⟶ restrictedPiFamily R c :=
  (DependentBaseChange.pullbackComparison (projection_pullback R c)).app (identityDisplay R) ≫
    (Over.pullback (restrictedComparison R c)).map (piSection R)

theorem pi_chart_baseChange :
    (Over.pullback c).map (piName R) ≫
      (SheafDependentProduct.baseChange (graphProjection R) (projection_pullback R c)).hom.app (piFamily R) =
        SheafDependentProduct.curry (restrictedProjection R c) (restrictedPiSection R c) :=
  SheafDependentProduct.baseChange_curry (graphProjection R) (projection_pullback R c) _ _ _

theorem pi_chart_evaluation :
    (Over.pullback (restrictedProjection R c)).map
      ((SheafDependentProduct.baseChange (graphProjection R) (projection_pullback R c)).hom.app (piFamily R)) ≫
      SheafDependentProduct.evaluation (restrictedProjection R c) (restrictedPiFamily R c) =
        (DependentBaseChange.pullbackComparison (projection_pullback R c)).app
          ((SheafDependentProduct.pi (graphProjection R)).obj (piFamily R)) ≫
          (Over.pullback (restrictedComparison R c)).map
            (SheafDependentProduct.evaluation (graphProjection R) (piFamily R)) :=
  SheafDependentProduct.baseChange_evaluation (graphProjection R) (projection_pullback R c) _
end Restriction

abbrev chartPiFamily (i : ChartIndex.{u}) := restrictedPiFamily R (representedChartMap R i)
abbrev chartPiSection (i : ChartIndex.{u}) := restrictedPiSection R (representedChartMap R i)
abbrev chart_pi_curry (i : ChartIndex.{u}) := pi_chart_baseChange R (representedChartMap R i)
abbrev chart_pi_evaluation (i : ChartIndex.{u}) := pi_chart_evaluation R (representedChartMap R i)

def overlapParameter : representable (base R) (torusObject R) ⟶ represented R :=
  (embedding (base R)).map (overlapZeroOver R ≫ chartOver R false)
theorem overlapParameter_eq : overlapParameter R =
    (embedding (base R)).map (overlapInfOver R ≫ chartOver R true) := by rw [overlapParameter, overlap_over]
abbrev overlapPiFamily := restrictedPiFamily R (overlapParameter R)
abbrev overlapPiSection := restrictedPiSection R (overlapParameter R)
abbrev overlap_pi_curry := pi_chart_baseChange R (overlapParameter R)
abbrev overlap_pi_evaluation := pi_chart_evaluation R (overlapParameter R)

/-- Use the original two-chart family, with effective descent of sheaf displays and every map. -/
def displayDescentEquivalence :=
  SheafDisplayFamilyDescent.overEquivalence (representedChartMap R) (represented_chart_cover R)

def localDisplay := (displayDescentEquivalence R).functor.obj (graphDisplay R)
def localFiberSwap : localDisplay R ⟶ localDisplay R :=
  (displayDescentEquivalence R).functor.map (fiberSwap R)

/-- The local objects are the explicit restrictions of the independently defined global display. -/
theorem localDisplay_obj (i : ChartIndex.{u}) : (localDisplay R).obj i =
    SplitSheaf.tySub (SplitSheaf.ofDisplay (graphProjection R)) (representedChartMap R i) := rfl

theorem localFiberSwap_hom (i : ChartIndex.{u}) : (localFiberSwap R).hom i =
    (SplitSheaf.restriction (representedChartMap R i)).map
      (SplitSheaf.fromOver.map (fiberSwap R)) := rfl

def overlapChartZero : representable (base R) (torusObject R) ⟶ representedChart R :=
  (embedding (base R)).map (overlapZeroOver R)
def overlapChartInf : representable (base R) (torusObject R) ⟶ representedChart R :=
  (embedding (base R)).map (overlapInfOver R)
theorem overlapChartZero_fac : overlapChartZero R ≫ representedChartMap R ⟨false⟩ = overlapParameter R :=
  ((embedding (base R)).map_comp _ _).symm
theorem overlapChartInf_fac : overlapChartInf R ≫ representedChartMap R ⟨true⟩ = overlapParameter R := by
  rw [overlapParameter_eq]
  exact ((embedding (base R)).map_comp _ _).symm

/-- The descent transition lives over the actual Laurent intersection. -/
def localOverlapIso :
    (SplitSheaf.restriction (overlapChartZero R)).obj ((localDisplay R).obj ⟨false⟩) ≅
      (SplitSheaf.restriction (overlapChartInf R)).obj ((localDisplay R).obj ⟨true⟩) :=
  (localDisplay R).iso (overlapParameter R) (overlapChartZero R) (overlapChartInf R)
    (overlapChartZero_fac R) (overlapChartInf_fac R)

/-- The nonidentity local maps respect that transition, retaining the full descent morphism. -/
theorem localFiberSwap_overlap :
    (SplitSheaf.restriction (overlapChartZero R)).map ((localFiberSwap R).hom ⟨false⟩) ≫
      (localOverlapIso R).hom = (localOverlapIso R).hom ≫
        (SplitSheaf.restriction (overlapChartInf R)).map ((localFiberSwap R).hom ⟨true⟩) :=
  (localFiberSwap R).comm _ _ _ (overlapChartZero_fac R) (overlapChartInf_fac R)

def recoveredDisplay := (displayDescentEquivalence R).inverse.obj (localDisplay R)
def recoveredFiberSwap : recoveredDisplay R ⟶ recoveredDisplay R :=
  (displayDescentEquivalence R).inverse.map (localFiberSwap R)

/-- The independently given global display is recovered by the existing descent equivalence. -/
def displayRecovery : recoveredDisplay R ≅ graphDisplay R :=
  ((displayDescentEquivalence R).unitIso.app (graphDisplay R)).symm

theorem fiberSwap_recovery : recoveredFiberSwap R ≫ (displayRecovery R).hom =
    (displayRecovery R).hom ≫ fiberSwap R :=
  (displayDescentEquivalence R).unitIso.inv.naturality (fiberSwap R)

theorem recoveredFiberSwap_ne_id [Nontrivial R] : recoveredFiberSwap R ≠ 𝟙 _ := by
  intro h
  have he := fiberSwap_recovery R
  rw [h, Category.id_comp] at he
  apply fiberSwap_ne_id R
  exact ((cancel_epi (displayRecovery R).hom).mp (by simpa using he)).symm
end OrdinaryProjectiveLine
