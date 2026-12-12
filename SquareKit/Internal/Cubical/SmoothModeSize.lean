import SquareKit.Internal.Cubical.SmoothPointExtension
import SquareKit.Internal.Cubical.SmoothLocalOperations
import SquareKit.Internal.Cubical.SmoothTreeSize
import SquareKit.Internal.Cubical.SmoothFromNative

/-! The same fiber bound works in both modes, including the empty product. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Presheaf Points IndexedTree
universe u v
variable {B C : Context.{u}} {q : B ⟶ C} {A W : Ordinary.{u}} {p : A ⟶ W}

abbrev PointBound (q : B ⟶ C) : Prop :=
  ∀ {I : Cubeᵒᵖ} (x : C.obj I), Small.{v} {y : B.obj I // q.app I y = x}

theorem SmallFibers.points (hp : SmallFibers.{u, v} p) : PointBound.{u, v} (p.app here) :=
  fun {_} x => hp (X := here) x

theorem PointBound.constant (hq : PointBound.{u, v} q) :
    SmallFibers.{u, v} (StageFilling.delta q) :=
  fun {_ _} x => hq x

theorem PointBound.codiscrete (hq : PointBound.{u, v} q) :
    SmallFibers.{u, v} (arrow q) := by
  intro X I w
  let Z (f : X ⟶ here) := {y : B.obj I // q.app I y = coord w f}
  have : ∀ f, Small.{v} (Z f) := fun f => hq (coord w f)
  let encode : {a : Value (space B) X I // atLabel (arrow q) a = w} → ∀ f, Z f :=
    fun a f => ⟨coord a.val f, (coord_arrow q a.val f).symm.trans
      (congrArg (fun z => coord z f) a.property)⟩
  apply small_of_injective (f := encode)
  intro a b h
  exact Subtype.ext (coord_ext fun f => congrArg Subtype.val (congrFun h f))

def Points.operations {F : Composition (StageFilling.delta q)} (hF : F.Lawful) :
    LocalOperations (arrow q) := ⟨_, Points.compose_lawful F hF, patching q⟩
end SquareKit.Cubical.SmoothModes
