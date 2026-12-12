import SquareKit.Internal.Cubical.SmoothPointFilling
import SquareKit.Internal.Cubical.SmoothDescentFilling
import Examples.SmoothPointFilling
import Examples.SmoothGeometricSite

/-! Real covering sieves and two different zero-weight equations. -/
set_option warningAsError true
noncomputable section
set_option autoImplicit false
namespace Examples.SmoothPointPatch
open CategoryTheory Opposite SquareKit SquareKit.Cubical SquareKit.Cubical.SmoothModes
open SmoothGeometricSite SmoothPresentationSite SmoothOpenSite
universe u

theorem joint_recovery (B : Cubical.Presheaf.Context.{u}) :
    let S := principalSieve line lineOpens
    S ≠ ⊤ ∧ Descent.eta (X := op (op line)) (pointMode.directImage.obj B) S ≫
      Descent.patch S (finite_topology_le _ line_cover) B = 𝟙 _ :=
  ⟨line_cover_proper, Descent.eta_patch _ _ _⟩

theorem empty_recovery (B : Cubical.Presheaf.Context.{u}) :
    Descent.eta (X := op (op zeroStage)) (pointMode.directImage.obj B) ⊥ ≫
      Descent.patch ⊥ (finite_topology_le _ empty_cover) B = 𝟙 _ :=
  Descent.eta_patch _ _ _

variable {U V W : Siteᵒᵖ} {I : Cubeᵒᵖ}

theorem zero_in_middle (g : U ⟶ V) (h : V ⟶ W) :
    let t := Cube.endpoint I.unop true
    let z := Cube.endpoint I.unop false
    Chain.Omit (I := I) (.step t g (.step z h (.last t))) (.step t (g ≫ h) (.last t))
      (𝟙 _) (𝟙 _) := .later _ _ (.first _ _)

theorem zero_at_end (A : Ordinary.{u}) (d : Descent A (X := U) ⊤ I)
    (g : U ⟶ V) (h : V ⟶ W) :
    let t := Cube.endpoint I.unop true
    let z := Cube.endpoint I.unop false
    d.get (𝟙 I) g trivial (.step t h (.last z)) (Or.inl rfl) =
      (A.map h).app I (d.get (𝟙 I) g trivial (.last t) rfl) := by
  intro t z
  have e := d.omit_zero (c := .step t h (.last z)) (W := V) (d := .last t)
    (𝟙 I) g trivial (Or.inl rfl) rfl (.final t h)
  simpa only [Category.comp_id] using e

/-- Apply the relative retraction to actual dependent tuples and recover
the supplied section, including its cubical substitution data. -/
theorem section_recovery {A : Ordinary.{u}} {Δ : Cubical.Presheaf.Context.{u}}
    (Z : Cubical.Presheaf.Family (A.obj (op point)))
    (a : Δ ⟶ A.obj U) (S : Sieve U.unop) (hs : S ∈ SmoothOpenSite.topology U.unop)
    (t : Cubical.Presheaf.Term (Cubical.Presheaf.reindex (atPoints Z U) a)) :
    let b := a ≫ (pointMode.adjunction.unit.app A).app U
    let π := Cubical.Presheaf.projection Z
    (compareStage Z a).symm (Descent.patchOver S hs π b
      (Descent.liftOver π b S (compareStage Z a t))) = t := by
  intro b π
  have e := Descent.leftInverse_patchOver_liftOver (X := U) S hs π b (compareStage Z a t)
  exact (congrArg (compareStage Z a).symm e).trans ((compareStage Z a).symm_apply_apply t)

open Cubical.Presheaf

/-- Both interval legs lie over the original parameter in the point
product comparison for a genuine cubical family. -/
theorem relative_leg {A : Ordinary.{u}} {Δ : Cubical.Presheaf.Context.{u}}
    (Z : Cubical.Presheaf.Family (A.obj (op point))) (a : Δ ⟶ A.obj U)
    (S : Sieve U.unop) (b : Bool)
    (d : Δ ⟶ Descent.pointData (X := U) S (total Z))
    (h : d ≫ Descent.post S (pointMode.directImage.map (projection Z)) =
      (a ≫ (pointMode.adjunction.unit.app A).app U) ≫
        Descent.eta (X := U) (pointMode.directImage.obj (A.obj (op point))) S) :
    liftSub (interval (Descent.pointData S (total Z))) d ≫ Descent.leg S (total Z) b ≫
      Descent.post S (pointMode.directImage.map (projection Z)) =
      projection (interval Δ) ≫ (a ≫ (pointMode.adjunction.unit.app A).app U) ≫
        Descent.eta (X := U) (pointMode.directImage.obj (A.obj (op point))) S :=
  Descent.leg_over S (total Z) b (projection Z) _ d h

/-- On a proper sieve, take the two faces at zero and the common face at one. -/
theorem joint_endpoints (B : Cubical.Presheaf.Context.{u}) :
    let S := principalSieve line lineOpens
    let D := Descent.pointData (X := op (op line)) S B
    let p := Descent.patch S (finite_topology_le _ line_cover) B
    (endpointSub D false ≫ Descent.leg S B false = 𝟙 D) ∧
    (endpointSub D false ≫ Descent.leg S B true = p ≫ Descent.eta _ S) ∧
    (endpointSub D true ≫ Descent.leg S B false = endpointSub D true ≫ Descent.leg S B true) :=
  ⟨Descent.leg_start _ _, Descent.leg_finish _ _ _, Descent.leg_joint _ _⟩

open CartesianHigherSeparation (Two)

/-- Regard the original De Morgan group nerve as a cubical set. -/
def nerve : Cubical.Presheaf.Context.{0} :=
  let pick : Cubeᵒᵖ ⥤ Cubical.Presheaf.terminal.{0}.Elements := {
    obj I := terminal.elementsMk I PUnit.unit
    map f := Functor.Elements.homMk f rfl }
  pick ⋙ GroupNerve.family Two terminal

/-- Either fallback on the group of order two fills coherent data
on the proper joint cover, with all parameter substitutions. -/
theorem joint_filling (g : Two) :
    (Descent.dataFilling (X := op (op line)) (B := nerve)
      (GroupNerve.chosenFilling g terminal) (principalSieve line lineOpens)
      (GroupNerve.chosenFilling_lawful g terminal)).Lawful :=
  Descent.dataFilling_lawful _ _

end Examples.SmoothPointPatch
