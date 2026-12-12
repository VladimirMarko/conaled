import SquareKit.Internal.Cubical.SmoothPointFilling
import SquareKit.Internal.Cubical.SmoothPointPatch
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

end Examples.SmoothPointPatch
