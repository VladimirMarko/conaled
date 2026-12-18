import Applications.Orbifolds.AtlasBibundle
import Examples.ActionMorita
import Examples.MixedQuotient

/-! A two-open disk refinement, its double prolongation and independent
controls on ineffective isotropy and nontrivial torsors. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Examples.AtlasProbe
open CategoryTheory SquareKit SmoothOpenSite SmoothQuarterTurnQuotient
open Orbifolds.AtlasProbe Orbifolds.QuarterTurn SmoothQuotientProbe
open Examples.ActionMorita
local notation "Sh" => Sheaf topology Type
variable {X : Sh}

example : StackLocalGeneration.LocallyGenerating SheafCover.topology
    (SheafActionRefinement.quotientTransformation (prolong (prolong action))
      (prolongMap (prolongMap ActionMorita.atlas.cover))) :=
  Orbifolds.AtlasProbe.generates action ActionMorita.atlas.cover

abbrev lifts :=
  includeCharts action ActionMorita.atlas.cover realBase ⋙
    includeCharts (prolong action) (prolongMap ActionMorita.atlas.cover) realBase

theorem distinct : lifts.obj (originObject false) ≠ lifts.obj (originObject true) := by
  intro h
  have e := congrArg (fun m => m.map ≫ dualSheafZero (dualSheaf ActionMorita.atlas.total) ≫
    dualSheafZero ActionMorita.atlas.total) h
  change ((originLift false ≫ constant _) ≫ constant _) ≫ _ =
    ((originLift true ≫ constant _) ≫ constant _) ≫ _ at e
  simp only [Category.assoc,← Category.assoc (constant _) (dualSheafZero _),
    constant_zero,Category.id_comp] at e
  exact originObjects_distinct
    (congrArg (fun k => SheafActionRefinement.Object.mk (a := action) (p := ActionMorita.atlas.cover) k) e)

abbrev tested :=
  lifts ⋙ SheafActionRefinement.quotient (prolong (prolong action))
    (prolongMap (prolongMap ActionMorita.atlas.cover)) ⋙ comparison (prolong action) realBase ⋙
    comparison action _

theorem arrows : tested.map ((ActionMorita.originArrowEquiv false true).symm quarterTurn) ≠
    tested.map chartChange := by
  intro h
  apply distinct_origin_labels
  apply lifts.map_injective
  apply (SheafActionRefinement.quotientFullyFaithful (prolong (prolong action)) (prolongMap (prolongMap ActionMorita.atlas.cover))).map_injective
  exact (comparison (prolong action) _).map_injective ((comparison action _).map_injective h)


example : SheafGroupoid.Bibundle.LeftPrincipal
    (bridge action (𝟙 SmoothQuarterTurnArcs.diskSheaf) ActionMorita.atlas.cover) :=
  principal _ _ _

def diskTransport (X : Sh) :=
  transport action (𝟙 SmoothQuarterTurnArcs.diskSheaf) ActionMorita.atlas.cover X

open Examples.MixedQuotient

abbrev pulled :=
  (families silent.original.action (𝟙 _) SmoothClutching.base).inverse.obj expanded

theorem still_twisted (m) : ¬ Nonempty (SheafActionQuotient.Arrow
    (SheafActionQuotient.chart silent.original.action m)
    ((families silent.original.action (𝟙 _) SmoothClutching.base).functor.obj pulled)) := by
  rintro ⟨e⟩
  exact SheafActionQuotient.not_chart_of_no_section expanded no_section m
    ⟨e ≫ (families silent.original.action (𝟙 _) SmoothClutching.base).counitIso.hom.app expanded⟩

open Examples.MixedTransport
abbrev back := (families exampleAction.original.action (𝟙 _) space).inverse

example :
    back.map ((exampleAction.quotientEquivalence space).functor.map
      ((SheafActionQuotient.chartArrowEquiv (a := MixedTransport.action) (𝟙 space) (𝟙 space)).symm
        (loopLabel loop rfl))) ≠
    back.map ((exampleAction.quotientEquivalence space).functor.map
      ((SheafActionQuotient.chartArrowEquiv (a := MixedTransport.action) (𝟙 space) (𝟙 space)).symm
        (loopLabel 1 rfl))) :=
  fun h => distinct_loops (back.map_injective h)

def diskSquare (X : Sh) := doubleSquare ActionMorita.action ActionMorita.atlas.cover X

local notation "D" => PresentationGeometry.infinitesimal topology
abbrev whole := 𝟙 SmoothQuarterTurnArcs.diskSheaf

def diskOverlap (X : Sh)
    (A : SplitSheaf.Ty (SheafRelation.product D (SheafRelation.product D X)))
    [Presheaf.IsLocallySurjective topology (SplitSheaf.p A).hom] :=
  onOverlap ActionMorita.action whole ActionMorita.atlas.cover X A

def unchanged := Orbifolds.AtlasProbe.identity ActionMorita.action ActionMorita.atlas.cover
def diskChain := chain ActionMorita.action whole ActionMorita.atlas.cover commonLeft.total

end Examples.AtlasProbe
