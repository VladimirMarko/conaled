import SquareKit.Internal.Cubical.SmoothPointFilling
import SquareKit.Internal.Cubical.GroupoidNerve
import Examples.CartesianHigherSeparation
import Examples.SmoothGeometricSite

/-! Two choices on the De Morgan nerve of the group of order two. Only
the group and its distinguished element come from the Cartesian example. -/
set_option warningAsError true
noncomputable section
set_option autoImplicit false
namespace Examples.SmoothPointFilling
open CategoryTheory Opposite SquareKit.Cubical SquareKit.Cubical.Presheaf SmoothModes
open Cartesian (GroupSystem)
open CartesianHigherSeparation (Two nontrivial nontrivial_ne_one)

abbrev base := Presheaf.terminal.{0}

def trivialTerm : Term (GroupNerve.family Two base) where
  val _ := GroupSystem.ofPotential (fun _ => 1)
  property _ := rfl

def readArrow (F : Filling (GroupNerve.family Two base)) : Two :=
  ((F.fill (projection (interval base)) (Cofibration.bot base)
    (OpenBox.empty _ trivialTerm)).val (freshExtension (base.elementsMk (.op ⟨0⟩) PUnit.unit))).arrow
      (fun _ => false) (fun _ => true)

theorem read_chosen (g : Two) : readArrow (GroupNerve.chosenFilling g base) = g := by
  simp only [readArrow, GroupNerve.chosenFilling, GroupNerve.Fill.fillSection,
    GroupNerve.Fill.value, GroupNerve.Fill.system, GroupSystem.reindex, GroupSystem.conjugate]
  have noFace (x : base.Elements) : ¬ (Cofibration.bot base).Full x := Bool.false_ne_true
  simp [GroupNerve.Fill.vertical, noFace, OpenBox.empty, trivialTerm,
    GroupSystem.ofPotential, freshExtension]

def liftChoice (g : Two) := atPointsFilling (A := constantMode.inverseImage.obj base)
  (Z := GroupNerve.family Two base) (op point) (GroupNerve.chosenFilling g base)

theorem lawful (g : Two) : (liftChoice g).Lawful :=
  atPointsFilling_lawful _ _ (GroupNerve.chosenFilling_lawful g base)

theorem choices_distinct : liftChoice 1 ≠ liftChoice nontrivial := by
  intro e
  have h := congrArg readArrow (atPointsFilling_injective_at_point (GroupNerve.family Two base) e)
  exact nontrivial_ne_one ((read_chosen _).symm.trans (h.symm.trans (read_chosen _)))

open SmoothGeometricSite SquareKit.SmoothOpenSite

theorem empty_choices (g h : Two) :
    atPointsFilling (A := constantMode.inverseImage.obj base)
      (Z := GroupNerve.family Two base) (op (op zeroStage)) (GroupNerve.chosenFilling g base) =
    atPointsFilling (A := constantMode.inverseImage.obj base)
      (Z := GroupNerve.family Two base) (op (op zeroStage)) (GroupNerve.chosenFilling h base) := by
  apply Filling.ext
  intro Δ p φ b
  apply Term.ext
  intro x
  funext i
  exact False.elim (point_mem ⊥ (finite_topology_le _ empty_cover) i.unop)

end Examples.SmoothPointFilling
