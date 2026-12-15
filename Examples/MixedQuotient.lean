import Applications.Orbifolds.MixedQuotient
import Examples.MixedTransport
import Examples.SmoothTorsors

/-! Clutching and ineffective symmetries on the independent double probe. -/
noncomputable section
namespace Examples.MixedQuotient
open CategoryTheory SquareKit SmoothOpenSite SheafActionQuotient
open Orbifolds.MixedTransport Orbifolds.QuarterTurn Examples.MixedTransport
open Examples.SmoothTorsors (nontrivialTorsor nontrivialTorsor_not_trivializable)
local notation "D" => PresentationGeometry.infinitesimal SmoothOpenSite.topology

/-- The symmetry acts trivially on the coordinate. The clutching of the
underlying C₄ torsor still prevents a global representative. -/
def silent : Orbifolds.MixedTransport.Action C4 1 where
  coord _ := SmoothAlgebra.projection
  one _ := rfl
  mul _ _ i := by
    apply Subtype.ext
    funext z
    rfl

private def unitMixed (U : SmoothPresentationSite.Siteᵒᵖ) :
    (Orbifolds.MixedTransport.Action.space 1).obj.obj U :=
  let k : Fin 1 → SmoothPresentationSite.Carrier U.unop.unop := fun _ => 0
  ((k,k),(k,fun _ => 1))

def twisted : Object silent.representation.action SmoothClutching.base where
  torsor := nontrivialTorsor
  value x _ := unitMixed x.obj
  natural {x y} f _ := by
    let h := (SmoothPresentationSite.smoothMap f.hom.unop.unop).toAlgHom
    exact Prod.ext (Prod.ext (funext fun _ => h.map_zero) (funext fun _ => h.map_zero))
      (Prod.ext (funext fun _ => h.map_zero) (funext fun _ => h.map_one))
  equivariant x g t := by
    apply (((isSheaf_iff_isSheaf_of_type _ _).mp
      (Orbifolds.MixedTransport.Action.space 1).property) _
      (Presheaf.imageSieve_mem SmoothOpenSite.topology (constantLabel C4) g)).isSeparatedFor.ext
    intro V f hf
    obtain ⟨k,hk⟩ := hf
    rw [silent.representation.action.natural, ← hk]
    exact ((silent.representation.act_constant _ k _).trans
      (silent.move_one (A := SmoothPresentationSite.Carrier V.unop) _)).symm

abbrev expanded := (silent.quotientEquivalence _).functor.obj twisted

theorem no_section : ¬ Nonempty (SplitSheaf.Tm expanded.torsor.family) := by
  intro h
  obtain ⟨i⟩ := (SheafTorsor.trivializable_iff_section expanded.torsor).mpr h
  exact nontrivialTorsor_not_trivializable
    ⟨i.reindex (parameterZero SmoothClutching.base ≫ parameterZero _)⟩

theorem distinct_loops :
    (exampleAction.quotientEquivalence space).functor.map
      ((chartArrowEquiv (a := action) (𝟙 space) (𝟙 space)).symm (loopLabel loop rfl)) ≠
    (exampleAction.quotientEquivalence space).functor.map
      ((chartArrowEquiv (a := action) (𝟙 space) (𝟙 space)).symm (loopLabel 1 rfl)) :=
  fun h => distinct ((exampleAction.quotientEquivalence space).functor.map_injective h)

/-- Use the torsor's own cover, where it has a tautological section. -/
abbrev cover := nontrivialTorsor.family
abbrev datum := Descent.canonicalDatum cover twisted

attribute [local instance] Orbifolds.MixedTransport.Action.projectCover

def gluedComparison :
    (silent.quotientEquivalence _).functor.obj datum.object ≅
      (silent.evaluateDatum datum).object :=
  (silent.gluing (A := cover)).app datum

/-- The two-step comparison retains the pulled-back clutching torsor. -/
example :
    (silent.quotientEquivalence SmoothClutching.base).functor ⋙ SheafActionQuotient.forget =
      SheafActionQuotient.forget ⋙ SheafTorsor.restriction
        (Orbifolds.MixedTransport.Action.project SmoothClutching.base) :=
  silent.quotient_forget _

example : restriction (SplitSheaf.p cover) ⋙ (silent.quotientEquivalence _).functor =
    (silent.quotientEquivalence _).functor ⋙ restriction
      (SheafFunction.parameterMap D (SheafFunction.parameterMap D (SplitSheaf.p cover))) :=
  silent.quotient_baseChange _

/-- Recover arbitrary quotient arrows, including those with no chart
description over the whole base. -/
example {X : Sheaf SmoothOpenSite.topology Type} (P Q : Object action X) :
    (P ⟶ Q) ≃ ((exampleAction.quotientEquivalence X).functor.obj P ⟶
      (exampleAction.quotientEquivalence X).functor.obj Q) :=
  (exampleAction.quotientEquivalence X).fullyFaithfulFunctor.homEquiv

/-- Gluing the evaluated transition maps cannot give a trivial torsor. -/
theorem glued_no_section :
    ¬ Nonempty (SplitSheaf.Tm (silent.evaluateDatum datum).object.torsor.family) := by
  intro h
  obtain ⟨i⟩ := (SheafTorsor.trivializable_iff_section _).mpr h
  let k := (silent.quotientEquivalence _).functor.map (Descent.canonicalRecovery cover twisted)
  exact no_section ((SheafTorsor.trivializable_iff_section _).mp
    ⟨(i.comp gluedComparison.inv.torsorArrow).comp k.torsorArrow⟩)

example (X Y : Sheaf SmoothOpenSite.topology Type) (f : Y ⟶ X) :
    restriction f ⋙ SmoothQuotientProbe.comparison exampleAction.original.action Y =
      SmoothQuotientProbe.comparison exampleAction.original.action X ⋙
        restriction (SheafFunction.parameterMap D f) :=
  SmoothQuotientProbe.comparison_baseChange _ _

end Examples.MixedQuotient
