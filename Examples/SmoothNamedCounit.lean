import SquareKit.Internal.Cubical.SmoothNamedCounit
import SquareKit.Internal.Cubical.SmoothFlatDiscrete
import SquareKit.Internal.Cubical.SmoothFiberCounit

/-! Substitute Flat and Path in the named counit, keeping the argument ordinary. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp
open CategoryTheory IndexedTree Points StageFilling Flat Vertical Syntax
universe u
namespace NamedCounit
variable {X : Ordinary.{u+1}}

example : (Source.outerExit Types.operations.{u}).read ≫ Types.nextMap =
    change (Types.classified Types.flatName) ≫ exit Types.operations :=
  Types.classified_exit Types.flatName

theorem twice (x : X ⟶ space (display Types.family)) :
    (Types.flatValue Types.flatName x rfl).counit.val =
      (x ≫ (Source.outerExit Types.operations).read) ≫ Types.nextMap :=
  Types.compositional_counit Types.flatName x rfl

example {K : Presheaf.Context.{u+1}} (x : δ K ⟶ space Types.family) :
    (Types.flatValue Types.flatName (introMap (display Types.family) x) rfl).counit.val =
      x ≫ Types.nextMap :=
  (twice _).trans (congrArg (· ≫ Types.nextMap) (Flat.beta (patch Types.family) (filled Types.operations.lawful) x))

variable (N : PathCode flatCodes.{u})
abbrev path := Types.path N.h N.marked Types.operations N.small

theorem path_argument (x : X ⟶ space (proj N.t N.ends)) :
    (Types.flatValue (path N) x rfl).counit.val =
      (x ≫ N.pathRead.read) ≫ Types.classifying (path N) :=
  Types.compositional_counit (path N) x rfl

example : N.pointRead = ((Evaluation.fromOps Types.operations).pull N.h).pull N.marked.square := by
  exact (Evaluation.fromOps_pull N.marked.square (Types.operations.pull N.h)).trans
    (congrArg (fun V => Evaluation.pull N.marked.square V)
      (Evaluation.fromOps_pull N.h Types.operations))

end NamedCounit
end SquareKit.Cubical.SmoothModes.Crisp
