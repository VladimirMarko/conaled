import Examples.NativeStructureCoherence
import SquareKit.Internal.Cubical.CartesianWitnesses
import SquareKit.Internal.Cubical.CartesianClassifierComparison
import SquareKit.Internal.Cubical.CartesianConstructorTransport

/-! The actual restricted integer Glue line and its independently chosen native comparison. -/

set_option autoImplicit false
set_option warningAsError true
namespace Examples.RestrictedIntegerComparison
open CategoryTheory SquareKit.Cubical

noncomputable abbrev admission {Γ : Presheaf.Context.{1}} :=
  Examples.NativeLatticeTransport.Presheaf.admission (Γ := Γ) ℤ
noncomputable abbrev shift {Γ : Presheaf.Context.{1}} :=
  Examples.NativeStructureCoherence.Presheaf.shift (admission (Γ := Γ)) 1
noncomputable abbrev witness {Γ : Presheaf.Context.{1}} :=
  (Examples.NativeStructureCoherence.Presheaf.move (admission (Γ := Γ)) 0 1).witness
noncomputable def path {Γ : Presheaf.Context.{1}} :=
  Presheaf.SmallUniverse.NativeUnivalence.ua (admission (Γ := Γ)).code admission.code shift.hom witness
noncomputable def B {Γ : Presheaf.Context.{1}} := Presheaf.SmallUniverse.liftedDecode (Presheaf.SmallUniverse.codeOfPath (path (Γ := Γ)))
noncomputable def R {Γ : Presheaf.Context.{1}} := Cartesian.relativeFamily (B (Γ := Γ))
noncomputable def integerSmall {Γ : Presheaf.Context.{1}} : Cartesian.SmallUniverse.SmallPresentation.Data (R (Γ := Γ)) where
  Fiber x := (Presheaf.SmallUniverse.decodePresentation (Presheaf.SmallUniverse.codeOfPath path)).Fiber ((Cartesian.intervalElements Γ).obj x)
  equiv x := (Presheaf.SmallUniverse.decodePresentation (Presheaf.SmallUniverse.codeOfPath path)).equiv ((Cartesian.intervalElements Γ).obj x)

noncomputable def universal := Cartesian.restrictFamily (Presheaf.SmallUniverse.liftedDecode (𝟙 Presheaf.smallFamilyCodes.{0}))
def universalSmall : Cartesian.SmallUniverse.SmallPresentation.Data universal where
  Fiber x := (Presheaf.SmallUniverse.decodePresentation (𝟙 Presheaf.smallFamilyCodes.{0})).Fiber ((Cartesian.elements _).obj x)
  equiv x := (Presheaf.SmallUniverse.decodePresentation (𝟙 Presheaf.smallFamilyCodes.{0})).equiv ((Cartesian.elements _).obj x)

abbrev terminal : Presheaf.Context.{1} := (Functor.const _).obj PUnit.{2}
noncomputable def actual (X : Type) := Examples.NativeLatticeTransport.Presheaf.admission (Γ := terminal) X
def point : terminal.Elements := terminal.elementsMk (.op ⟨0⟩) PUnit.unit
noncomputable def universePoint (X : Type) : (Cartesian.restrict Presheaf.smallFamilyCodes.{0}).Elements :=
  (Cartesian.restrict Presheaf.smallFamilyCodes.{0}).elementsMk (.op ⟨0⟩) ((actual X).code.app (.op ⟨0⟩) PUnit.unit)
noncomputable def fiber (X : Type) : universal.obj (universePoint X) ≃ X :=
  ((actual X).decoding.app point).toEquiv.trans Equiv.ulift

theorem no_constant_host (S : Type 1) : ¬ Nonempty (universal ≅ Cartesian.constantFamily _ S) := by
  rintro ⟨e⟩
  let unit : S ≃ Unit := ((e.app (universePoint Unit)).symm.toEquiv).trans (fiber Unit)
  let bool : S ≃ Bool := ((e.app (universePoint Bool)).symm.toEquiv).trans (fiber Bool)
  have h : bool.symm false = bool.symm true := unit.injective (Subsingleton.elim _ _)
  have h' : (false : Bool) = true := bool.symm.injective h
  cases h'

-- An actual Glue fiber, including face data at every later restriction.
section Glue
universe u
open SquareKit.Cubical.Presheaf
variable {Γ : Context.{u}} (φ : Cofibration Γ) (A : Family Γ)
  (T : Family (restrictContext φ)) (e : T ≅ reindex A (restrictInclusion φ))
def fromAmbient (x : Γ.Elements) (a : A.obj x) : Glue.CompatibleElement φ A T e.hom x where
  ambient := a
  face f h := e.inv.app (Glue.faceObj φ _ h) (A.map f a)
  naturality f g h := by
    exact (e.inv.naturality_apply (Glue.faceHom φ g h) (A.map f a)).symm.trans
      (congrArg (e.inv.app _) (A.map_comp_apply f g a).symm)
  compatible f h := e.inv_hom_id_app_apply _ _
theorem ambient_bijective (x : Γ.Elements) :
    Function.Bijective (fun s : Glue.CompatibleElement φ A T e.hom x => s.ambient) := by
  constructor
  · intro s t h
    apply Glue.CompatibleElement.ext φ A T e.hom h
    intro y f hy
    apply (e.app (Glue.faceObj φ y hy)).toEquiv.injective
    exact (s.compatible f hy).trans ((congrArg (A.map f) h).trans (t.compatible f hy).symm)
  · intro a
    exact ⟨fromAmbient φ A T e x a, rfl⟩
theorem glue_unglue_bijective (x : Γ.Elements) :
    Function.Bijective ((Glue.unglue φ A T e.hom).app x) :=
  (ambient_bijective φ A T e x).comp ((Glue.familyIso φ A T e.hom).app x).toEquiv.bijective
end Glue

-- Both precise admission interfaces, with lawfulness kept as a separate input.
noncomputable def integerAdmission {Γ : Presheaf.Context.{1}} (F : Cartesian.Filling (R (Γ := Γ))) (hF : F.Lawful) :=
  Cartesian.SmallUniverse.LargeConstructors.construct integerSmall F hF
noncomputable def universalAdmission (F : Cartesian.Filling universal) (hF : F.Lawful) :=
  Cartesian.SmallUniverse.LargeConstructors.construct universalSmall F hF

end Examples.RestrictedIntegerComparison
namespace Examples.RestrictedIntegerComparison
open CategoryTheory SquareKit.Cubical
noncomputable def targetAdmission {Γ : Presheaf.Context.{1}} :=
  Examples.NativeLatticeTransport.Cartesian.admission (Γ := Cartesian.restrict Γ) ℤ
noncomputable def endpointZero {Γ : Presheaf.Context.{1}} :
    Cartesian.reindex (R (Γ := Γ)) (Cartesian.endpointSub _ false) ≅
      Cartesian.SmallUniverse.liftedDecode targetAdmission.code :=
  Functor.isoWhiskerLeft (Cartesian.elements Γ)
    (eqToIso (Presheaf.SmallUniverse.NativeUnivalence.decode_zero path) ≪≫ admission.decoding) ≪≫
      targetAdmission.decoding.symm
noncomputable def endpointOne {Γ : Presheaf.Context.{1}} :
    Cartesian.reindex (R (Γ := Γ)) (Cartesian.endpointSub _ true) ≅
      Cartesian.SmallUniverse.liftedDecode targetAdmission.code :=
  Functor.isoWhiskerLeft (Cartesian.elements Γ)
    (eqToIso (Presheaf.SmallUniverse.NativeUnivalence.decode_one path) ≪≫ admission.decoding) ≪≫
      targetAdmission.decoding.symm
end Examples.RestrictedIntegerComparison
namespace Examples.RestrictedIntegerComparison
open CategoryTheory SquareKit.Cubical
noncomputable def toNative {Γ : Presheaf.Context.{1}} {A B : Presheaf.Family Γ}
    {f : A ⟶ B} (E : Cartesian.Equivalence f) :
    Cartesian.HomotopyEquivalence (Cartesian.restrictFamilyMap f) where
  fibers := E.fibers.reindex (Cartesian.totalComparison B).inv
end Examples.RestrictedIntegerComparison
namespace Examples.RestrictedIntegerComparison
open CategoryTheory SquareKit.Cubical
noncomputable def chartShift {Γ : Presheaf.Context.{1}} {Δ : Presheaf.Context.{0}}
    (σ : Presheaf.raisedContext Δ ⟶ Γ) :
    Presheaf.decode (σ ≫ (admission (Γ := Γ)).code) ≅ Presheaf.decode (σ ≫ admission.code) where
  hom := Presheaf.SmallUniverse.lowerChartMap admission.code admission.code σ shift.hom
  inv := Presheaf.SmallUniverse.lowerChartMap admission.code admission.code σ shift.inv
  hom_inv_id := by
    ext x z
    exact congrArg (fun k => (k.app (σ.mapElements.obj ((Presheaf.raisedElements Δ).obj x)) (ULift.up z)).down)
      (shift (Γ := Γ)).hom_inv_id
  inv_hom_id := by
    ext x z
    exact congrArg (fun k => (k.app (σ.mapElements.obj ((Presheaf.raisedElements Δ).obj x)) (ULift.up z)).down)
      (shift (Γ := Γ)).inv_hom_id
end Examples.RestrictedIntegerComparison
namespace Examples.RestrictedIntegerComparison
open CategoryTheory SquareKit.Cubical.Presheaf
noncomputable def boundaryIso {Δ : Context.{0}}
    (a b : raisedContext Δ ⟶ smallFamilyCodes.{0}) (k : decode a ≅ decode b) :
    decode (CodeSystem.boundary a b) ≅ reindex (decode (Univalence.ambient b))
      (restrictInclusion Univalence.face) := by
  let f := Univalence.boundaryMap a b k.hom
  have hl (y) : Function.Bijective ((Univalence.boundaryLeft a b k.hom).app y) :=
    ((Functor.isoWhiskerLeft (restrictInclusion (intervalFace Δ false) ≫ projection (interval Δ)).mapElements k).app y).toEquiv.bijective.comp
      ((eqToIso (Univalence.boundary_left a b)).app y).toEquiv.bijective
  have hr (y) : Function.Bijective ((Univalence.boundaryRight a b).app y) :=
    ((eqToIso (Univalence.boundary_right a b)).app y).toEquiv.bijective
  have hf (x) : Function.Bijective (f.app x) := by
    change Function.Bijective (CodeSystem.Maps.value _ _ x)
    by_cases h : (intervalFace Δ false).Full (CodeSystem.Maps.original x)
    · have hv := funext (CodeSystem.Maps.value_left (Univalence.boundaryLeft a b k.hom)
        (Univalence.boundaryRight a b) x h)
      rw [hv]
      exact hl _
    · have hh := (((Cofibration.full_join _ _ _).mp x.val.property).resolve_left h)
      have hv := funext (CodeSystem.Maps.value_right (Univalence.boundaryLeft a b k.hom)
        (Univalence.boundaryRight a b)
        (CodeSystem.Maps.disjoint_compatible _ _ intervalFace_disjoint) x hh)
      rw [hv]
      exact hr _
  letI : ∀ x, IsIso (f.app x) := fun x => (isIso_iff_bijective _).mpr (hf x)
  letI : IsIso f := NatIso.isIso_of_isIso_app f
  exact asIso f
end Examples.RestrictedIntegerComparison
namespace Examples.RestrictedIntegerComparison
open CategoryTheory SquareKit.Cubical.Presheaf
noncomputable def smallUnglueIso {Δ : Context.{0}}
    (a b : raisedContext Δ ⟶ smallFamilyCodes.{0}) (k : decode a ≅ decode b)
    (E : HomotopyEquivalence k.hom) :
    decode (Univalence.uaCode a b k.hom E) ≅
      reindex (decode b) (projection (interval Δ)) := by
  let g := Univalence.unglueLine a b k.hom E
  have hg (x) : Function.Bijective (g.app x) := by
    change Function.Bijective ((Glue.codeUnglue _ _ _ _ _).app x)
    rw [Glue.codeUnglue_native]
    exact (glue_unglue_bijective _ _ _ (boundaryIso a b k) x).comp
      ((Glue.codeNativeIso _ _ _ _ _).app x).toEquiv.bijective
  letI : ∀ x, IsIso (g.app x) := fun x => (isIso_iff_bijective _).mpr (hg x)
  letI : IsIso g := NatIso.isIso_of_isIso_app g
  exact asIso g
end Examples.RestrictedIntegerComparison
namespace Examples.RestrictedIntegerComparison
open CategoryTheory SquareKit.Cubical.Cartesian
abbrev Γ₀ := restrict terminal
abbrev Γ₁ := total (interval Γ₀)
abbrev Δ₂ := total (interval Γ₁)
def r : Term (interval Δ₂) := Term.reindex (generic (interval Γ₀)) (projection (interval Γ₁))
def s : Term (interval Δ₂) := generic (interval Γ₁)
def diagonalTube : Subcontext Δ₂ := Subcontext.intervalEq r s
def diagonal : Γ₁ ⟶ Δ₂ := pair (𝟙 Γ₁) (generic (interval Γ₀))
theorem diagonal_tube_top : diagonalTube.reindex diagonal = Subcontext.top := by
  apply Subcontext.ext
  intro x
  exact ⟨fun _ => trivial, fun _ => rfl⟩
noncomputable def diagonalCofibration : Cofibration Δ₂ := diagonalTube.toCofibration
end Examples.RestrictedIntegerComparison
namespace Examples.RestrictedIntegerComparison
open CategoryTheory SquareKit.Cubical.Presheaf
noncomputable def integerUnglue {Γ : Context.{1}} :
    B (Γ := Γ) ⟶ reindex (SmallUniverse.liftedDecode admission.code) (projection (interval Γ)) :=
  SmallUniverse.NativeUnivalence.unglue admission.code admission.code shift.hom witness
noncomputable def integerUnglueIso {Γ : Context.{1}} :
    B (Γ := Γ) ≅ reindex (SmallUniverse.liftedDecode admission.code) (projection (interval Γ)) := by
  have hg (x) : Function.Bijective ((integerUnglue (Γ := Γ)).app x) := by
    let σ := SmallUniverse.chart (intervalBase x)
    let E := SmallUniverse.lowerChartEquivalence admission.code admission.code σ shift.hom witness
    have hc := ((smallUnglueIso (σ ≫ admission.code) (σ ≫ admission.code) (chartShift σ) E).app
      (SmallUniverse.NativeUnivalence.smallPoint x)).toEquiv.bijective
    exact (Equiv.cast (congrArg (SmallUniverse.liftedDecode admission.code).obj
      (SmallUniverse.NativeUnivalence.chartBasePoint_eq x))).bijective.comp
      (Equiv.ulift.symm.bijective.comp (hc.comp Equiv.ulift.bijective))
  letI : ∀ x, IsIso ((integerUnglue (Γ := Γ)).app x) := fun x => (isIso_iff_bijective _).mpr (hg x)
  letI : IsIso (integerUnglue (Γ := Γ)) := NatIso.isIso_of_isIso_app _
  exact asIso integerUnglue
noncomputable def integerPresentation {Γ : Context.{1}} :
    R (Γ := Γ) ≅ SquareKit.Cubical.Cartesian.constantFamily _ (ULift.{1} ℤ) :=
  Functor.isoWhiskerLeft (SquareKit.Cubical.Cartesian.intervalElements Γ)
    (integerUnglueIso ≪≫ Functor.isoWhiskerLeft (projection (interval Γ)).mapElements admission.decoding)
end Examples.RestrictedIntegerComparison
namespace Examples.RestrictedIntegerComparison
open CategoryTheory SquareKit.Cubical
noncomputable def admittedInteger {Γ : Presheaf.Context.{1}} :=
  integerAdmission (Γ := Γ) (Cartesian.presentedFilling integerPresentation)
    (Cartesian.presentedFilling_lawful integerPresentation)
example {Γ : Presheaf.Context.{1}} :
    Functor.whiskerLeft (Presheaf.endpointSub Γ false).mapElements integerUnglue =
      eqToHom (Presheaf.SmallUniverse.NativeUnivalence.decode_zero path) ≫ shift.hom :=
  Presheaf.SmallUniverse.NativeUnivalence.unglue_zero admission.code admission.code shift.hom witness
example {Γ : Presheaf.Context.{1}} :
    Functor.whiskerLeft (Presheaf.endpointSub Γ true).mapElements integerUnglue =
      eqToHom (Presheaf.SmallUniverse.NativeUnivalence.decode_one path) :=
  Presheaf.SmallUniverse.NativeUnivalence.unglue_one admission.code admission.code shift.hom witness
end Examples.RestrictedIntegerComparison
namespace Examples.RestrictedIntegerComparison
open CategoryTheory SquareKit.Cubical.Cartesian
example (F : Filling universal) (hF : F.Lawful)
    (p : total (interval Δ₂) ⟶ restrict SquareKit.Cubical.Presheaf.smallFamilyCodes.{0})
    (b : OpenBox (reindex universal p) diagonalTube r) :
    F.fill (intervalSub diagonal ≫ p) (diagonalTube.reindex diagonal)
      (Term.reindex r diagonal) (b.reindex diagonal) =
      Term.reindex (F.fill p diagonalTube r b) (intervalSub diagonal) :=
  hF.uniform p diagonalTube r b diagonal
end Examples.RestrictedIntegerComparison
namespace Examples.RestrictedIntegerComparison
open CategoryTheory SquareKit.Cubical
noncomputable def carrierComparison {Γ : Presheaf.Context.{1}} :
    Cartesian.restrictFamily (Presheaf.SmallUniverse.liftedDecode (admission (Γ := Γ)).code) ≅
      Cartesian.SmallUniverse.liftedDecode targetAdmission.code :=
  Functor.isoWhiskerLeft (Cartesian.elements Γ) admission.decoding ≪≫ targetAdmission.decoding.symm
noncomputable def targetShift {Γ : Presheaf.Context.{1}} :=
  Examples.NativeStructureCoherence.Cartesian.shift (targetAdmission (Γ := Γ)) 1
noncomputable def transportedWitness {Γ : Presheaf.Context.{1}} :=
  (toNative (Cartesian.restrictEquivalence (witness (Γ := Γ)))).conjugateIso
    carrierComparison.symm carrierComparison
theorem transported_map {Γ : Presheaf.Context.{1}} :
    carrierComparison.inv ≫ Cartesian.restrictFamilyMap (shift (Γ := Γ)).hom ≫ carrierComparison.hom =
      targetShift.hom := by
  ext x z
  change targetAdmission.decoding.inv.app x
    (admission.decoding.hom.app ((Cartesian.elements Γ).obj x)
      (admission.decoding.inv.app ((Cartesian.elements Γ).obj x)
        (ULift.up ((admission.decoding.hom.app ((Cartesian.elements Γ).obj x)
          (admission.decoding.inv.app ((Cartesian.elements Γ).obj x)
            (targetAdmission.decoding.hom.app x z))).down + 1)))) = _
  rw [admission.decoding.inv_hom_id_app_apply, admission.decoding.inv_hom_id_app_apply]
  rfl
end Examples.RestrictedIntegerComparison
namespace Examples.RestrictedIntegerComparison
open CategoryTheory SquareKit.Cubical
noncomputable def targetWitness {Γ : Presheaf.Context.{1}} :=
  (Examples.NativeStructureCoherence.Cartesian.move (targetAdmission (Γ := Γ)) 0 1).witness
noncomputable def transportedRecord {Γ : Presheaf.Context.{1}} :
    Σ f : Cartesian.SmallUniverse.liftedDecode (targetAdmission (Γ := Γ)).code ⟶
      Cartesian.SmallUniverse.liftedDecode targetAdmission.code, Cartesian.HomotopyEquivalence f :=
  ⟨_, transportedWitness⟩
theorem full_witness_comparison {Γ : Presheaf.Context.{1}} :
    transportedRecord (Γ := Γ) = ⟨targetShift.hom, targetWitness⟩ :=
  Cartesian.ClassifierComparison.DiscreteRecords.record_eq_iso targetAdmission.decoding targetShift
    (Cartesian.SmallUniverse.NativeDecode.filling targetAdmission.code)
    (Cartesian.SmallUniverse.NativeDecode.filling_lawful targetAdmission.code)
    transportedRecord transported_map

theorem inverse_comparison {Γ : Presheaf.Context.{1}} :
    (transportedRecord (Γ := Γ)).2.selectedInverse = targetWitness.selectedInverse :=
  by rw [full_witness_comparison]; rfl

-- Aligning the map exposes equality of the complete fiber contraction records.
theorem aligned_witness_comparison {Γ : Presheaf.Context.{1}} :
    (transported_map (Γ := Γ) ▸ transportedWitness) = targetWitness :=
  Cartesian.ClassifierComparison.DiscreteRecords.iso_witness_unique targetAdmission.decoding targetShift _ _
end Examples.RestrictedIntegerComparison
namespace Examples.RestrictedIntegerComparison
open CategoryTheory SquareKit.Cubical
theorem to_native_injective {Γ : Presheaf.Context.{1}} {A B : Presheaf.Family Γ}
    {f : A ⟶ B} : Function.Injective (toNative (f := f)) := by
  intro E D h
  have hf := congrArg (fun w : Cartesian.HomotopyEquivalence (Cartesian.restrictFamilyMap f) =>
    w.fibers.reindex (Cartesian.totalComparison B).hom) h
  change (E.fibers.reindex (Cartesian.totalComparison B).inv).reindex (Cartesian.totalComparison B).hom =
    (D.fibers.reindex (Cartesian.totalComparison B).inv).reindex (Cartesian.totalComparison B).hom at hf
  change E.fibers = D.fibers at hf
  cases E
  cases D
  cases hf
  rfl

theorem native_restriction_recovers {Γ : Presheaf.Context.{1}} {A B : Presheaf.Family Γ}
    {f : A ⟶ B} : Function.Injective
      (fun E : Presheaf.HomotopyEquivalence f => toNative (Cartesian.restrictEquivalence E)) :=
  to_native_injective.comp Cartesian.restrictEquivalence_injective
end Examples.RestrictedIntegerComparison
namespace Examples.RestrictedIntegerComparison
open CategoryTheory SquareKit.Cubical
example {Γ : Presheaf.Context.{1}} :
    (transported_map (Γ := Γ) ▸ transportedWitness).fibers = targetWitness.fibers :=
  congrArg (fun E : Cartesian.HomotopyEquivalence (targetShift (Γ := Γ)).hom => E.fibers)
    aligned_witness_comparison
example {Γ : Presheaf.Context.{1}} :
    (transported_map (Γ := Γ) ▸ transportedWitness).fibers.center = targetWitness.fibers.center :=
  congrArg (fun E : Cartesian.HomotopyEquivalence (targetShift (Γ := Γ)).hom => E.fibers.center)
    aligned_witness_comparison
example {Γ : Presheaf.Context.{1}} :
    HEq (transported_map (Γ := Γ) ▸ transportedWitness).fibers.contraction (targetWitness (Γ := Γ)).fibers.contraction := by
  have congr (E H : Cartesian.HomotopyEquivalence (targetShift (Γ := Γ)).hom) (h : E = H) :
      HEq E.fibers.contraction H.fibers.contraction := by
    cases h
    rfl
  exact congr _ _ aligned_witness_comparison
end Examples.RestrictedIntegerComparison
namespace Examples.RestrictedIntegerComparison
open CategoryTheory SquareKit.Cubical
noncomputable def reindexRecord {Γ Δ : Cartesian.Context.{1}} {A : Cartesian.Family Γ}
    (e : Σ f : A ⟶ A, Cartesian.HomotopyEquivalence f) (σ : Δ ⟶ Γ) :
    Σ f : Cartesian.reindex A σ ⟶ Cartesian.reindex A σ, Cartesian.HomotopyEquivalence f :=
  ⟨Functor.whiskerLeft σ.mapElements e.1, e.2.reindex σ⟩
theorem interval_witness_comparison {Γ : Presheaf.Context.{1}} :
    reindexRecord (transportedRecord (Γ := Γ)) (Cartesian.projection (Cartesian.interval (Cartesian.restrict Γ))) =
      reindexRecord ⟨targetShift.hom, targetWitness⟩ (Cartesian.projection (Cartesian.interval (Cartesian.restrict Γ))) :=
  congrArg (fun e => reindexRecord e (Cartesian.projection (Cartesian.interval (Cartesian.restrict Γ))))
    full_witness_comparison
end Examples.RestrictedIntegerComparison
namespace Examples.RestrictedIntegerComparison
open CategoryTheory SquareKit.Cubical
example {Γ : Presheaf.Context.{1}} : R (Γ := Γ) =
    Cartesian.reindex (Cartesian.restrictFamily B) (Cartesian.intervalContextInclusion Γ) := rfl

def twoVariablePoint : Δ₂.Elements := Δ₂.elementsMk (.op ⟨2⟩)
  ⟨⟨PUnit.unit, ⟨fun _ => Cartesian.Dim.var 0⟩⟩, ⟨fun _ => Cartesian.Dim.var 1⟩⟩
theorem diagonal_not_full : ¬ diagonalTube.Holds twoVariablePoint := by
  intro h
  have hh : (0 : Fin 2) = 1 := Cartesian.Dim.var.inj (congrArg (fun k => k.down 0) h)
  exact (by decide : (0 : Fin 2) ≠ 1) hh
end Examples.RestrictedIntegerComparison


set_option autoImplicit false
namespace Examples.RestrictedIntegerComparison
open CategoryTheory SquareKit.Cubical Cartesian

universe u

theorem presented_transport_observation {Ξ : Context.{u}}
    {A : Family (total (interval Ξ))} {S : Type u}
    (e : A ≅ constantFamily _ S) (F : Filling A) (hF : F.Lawful)
    (r s : Term (interval Ξ)) :
    IntervalTransport.map F r s ≫
        Functor.whiskerLeft (graph s).mapElements e.hom =
      Functor.whiskerLeft (graph r).mapElements e.hom := by
  ext x a
  let π := projection (reindex A (graph r))
  let z := IntervalTransport.line F r π (generic _)
  let v := Term.map (Functor.whiskerLeft (intervalSub π).mapElements e.hom) z
  exact (constant_section_interval v (extendObj _ x a) (s.val x) (r.val x)).trans
    (congrArg (fun t => e.hom.app ((graph r).mapElements.obj x)
      (t.val (extendObj _ x a))) (IntervalTransport.line_source F hF r π (generic _)))

variable {Γ : Presheaf.Context.{1}}
open SmallUniverse NativeUnivalence

noncomputable def endpointCode (b : Bool) : restrict Γ ⟶ smallFamilyCodes.{0} :=
  endpointSub _ b ≫ (admittedInteger (Γ := Γ)).code

noncomputable def classifiedPath : Term (paths (endpointCode (Γ := Γ) false)
    (endpointCode (Γ := Γ) true)) := admittedInteger.codePath

noncomputable def endpointIso (b : Bool) :
    liftedDecode (endpointCode (Γ := Γ) b) ≅ liftedDecode targetAdmission.code :=
  by
    cases b
    · exact Functor.isoWhiskerLeft (endpointSub _ false).mapElements
        admittedInteger.decoding ≪≫ endpointZero
    · exact Functor.isoWhiskerLeft (endpointSub _ true).mapElements
        admittedInteger.decoding ≪≫ endpointOne

noncomputable def decodedPresentation : liftedDecode (admittedInteger (Γ := Γ)).code ≅
    constantFamily _ (ULift.{1} ℤ) := admittedInteger.decoding ≪≫ integerPresentation

theorem classified_transport_observation :
    pathToMap (classifiedPath (Γ := Γ)) ≫
        Functor.whiskerLeft (endpointSub _ true).mapElements decodedPresentation.hom =
      Functor.whiskerLeft (endpointSub _ false).mapElements decodedPresentation.hom := by
  change pathToMap (admittedInteger (Γ := Γ)).codePath ≫ _ = _
  rw [SmallUniverse.LargeConstructors.Result.codePath_transport]
  exact presented_transport_observation decodedPresentation
    (NativeDecode.filling admittedInteger.code) (NativeDecode.filling_lawful _)
    (endpoint _ false) (endpoint _ true)


theorem presentation_one :
    Functor.whiskerLeft (endpointSub _ true).mapElements (integerPresentation (Γ := Γ)).hom =
      endpointOne.hom ≫ targetAdmission.decoding.hom := by
  change Functor.whiskerLeft (elements Γ)
      (Functor.whiskerLeft (Presheaf.endpointSub Γ true).mapElements integerUnglue ≫
        admission.decoding.hom) =
    (Functor.whiskerLeft (elements Γ)
      ((eqToHom (Presheaf.SmallUniverse.NativeUnivalence.decode_one path)) ≫
        admission.decoding.hom) ≫ targetAdmission.decoding.inv) ≫ targetAdmission.decoding.hom
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact congrArg (fun f => Functor.whiskerLeft (elements Γ) (f ≫ admission.decoding.hom))
    (Presheaf.SmallUniverse.NativeUnivalence.unglue_one
      (admission (Γ := Γ)).code admission.code shift.hom witness)

set_option backward.isDefEq.respectTransparency false in
theorem presentation_zero :
    Functor.whiskerLeft (endpointSub _ false).mapElements (integerPresentation (Γ := Γ)).hom =
      endpointZero.hom ≫ targetShift.hom ≫ targetAdmission.decoding.hom := by
  change Functor.whiskerLeft (elements Γ)
      (Functor.whiskerLeft (Presheaf.endpointSub Γ false).mapElements integerUnglue ≫
        admission.decoding.hom) =
    (Functor.whiskerLeft (elements Γ)
      ((eqToHom (Presheaf.SmallUniverse.NativeUnivalence.decode_zero path)) ≫
        admission.decoding.hom) ≫ targetAdmission.decoding.inv) ≫
          targetShift.hom ≫ targetAdmission.decoding.hom
  have h := Presheaf.SmallUniverse.NativeUnivalence.unglue_zero
      (admission (Γ := Γ)).code admission.code shift.hom witness
  change Functor.whiskerLeft (Presheaf.endpointSub Γ false).mapElements integerUnglue = _ at h
  have hs : (shift (Γ := Γ)).hom ≫ admission.decoding.hom =
      admission.decoding.hom ≫ (Presheaf.StructureIdentity.Native.constantIso
        (Equiv.ulift.trans ((Examples.NativeStructureCoherence.translation 1).trans Equiv.ulift.symm))).hom := by
    simp [shift, Examples.NativeStructureCoherence.Presheaf.shift,
      Presheaf.StructureIdentity.Native.presentedCarrierIso, Category.assoc]
  have ht : (targetAdmission (Γ := Γ)).decoding.inv ≫ targetShift.hom ≫
      targetAdmission.decoding.hom = (StructureIdentity.Native.constantIso
        (Equiv.ulift.trans ((Examples.NativeStructureCoherence.translation 1).trans Equiv.ulift.symm))).hom := by
    simp [targetShift, Examples.NativeStructureCoherence.Cartesian.shift,
      StructureIdentity.Native.presentedCarrierIso, Category.assoc]
  rw [h, Category.assoc, hs, Category.assoc, ht]
  rw [Functor.whiskerLeft_comp, Functor.whiskerLeft_comp, Functor.whiskerLeft_comp]
  rw [Category.assoc]
  congr 1

theorem decoded_presentation_one :
    Functor.whiskerLeft (endpointSub _ true).mapElements (decodedPresentation (Γ := Γ)).hom =
      (endpointIso true).hom ≫ targetAdmission.decoding.hom := by
  change Functor.whiskerLeft (endpointSub _ true).mapElements admittedInteger.decoding.hom ≫
    Functor.whiskerLeft (endpointSub _ true).mapElements integerPresentation.hom =
      (Functor.whiskerLeft (endpointSub _ true).mapElements admittedInteger.decoding.hom ≫
        endpointOne.hom) ≫ targetAdmission.decoding.hom
  rw [presentation_one, Category.assoc]

theorem decoded_presentation_zero :
    Functor.whiskerLeft (endpointSub _ false).mapElements (decodedPresentation (Γ := Γ)).hom =
      (endpointIso false).hom ≫ targetShift.hom ≫ targetAdmission.decoding.hom := by
  change Functor.whiskerLeft (endpointSub _ false).mapElements admittedInteger.decoding.hom ≫
    Functor.whiskerLeft (endpointSub _ false).mapElements integerPresentation.hom =
      (Functor.whiskerLeft (endpointSub _ false).mapElements admittedInteger.decoding.hom ≫
        endpointZero.hom) ≫ targetShift.hom ≫ targetAdmission.decoding.hom
  rw [presentation_zero, Category.assoc]

theorem classified_transport :
    pathToMap (classifiedPath (Γ := Γ)) ≫ (endpointIso true).hom =
      (endpointIso false).hom ≫ targetShift.hom := by
  apply (cancel_mono targetAdmission.decoding.hom).1
  rw [Category.assoc, ← decoded_presentation_one, classified_transport_observation,
    decoded_presentation_zero, Category.assoc]


end Examples.RestrictedIntegerComparison

set_option autoImplicit false
namespace Examples.RestrictedIntegerComparison.EndpointAdjustment
open CategoryTheory SquareKit.Cubical.Cartesian SmallUniverse NativeUnivalence
open StructureIdentity.Coherence
universe u
variable {Ξ : Context.{u+1}} {a b c : Ξ ⟶ smallFamilyCodes.{u}}
noncomputable def isoWitness (e : liftedDecode a ≅ liftedDecode b) : HomotopyEquivalence e.hom :=
  HomotopyEquivalence.ofIso e (NativeDecode.filling b) (NativeDecode.filling_lawful b)
noncomputable def isoPath (e : liftedDecode a ≅ liftedDecode b) : Term (paths a b) :=
  ua a b e.hom (isoWitness (a := a) (b := b) e)
noncomputable def reversed (e : liftedDecode a ≅ liftedDecode b) : Term (paths b a) :=
  homogeneousReverse (SmallUniverse.filling Ξ) (SmallUniverse.filling_lawful Ξ) (isoPath (a := a) (b := b) e)
noncomputable def first (e : liftedDecode a ≅ liftedDecode c) (q : Term (paths a b)) :
    Term (paths c b) :=
  homogeneousConcat (SmallUniverse.filling Ξ) (SmallUniverse.filling_lawful Ξ) (reversed (a := a) (b := c) e) q
noncomputable def adjusted (e : liftedDecode a ≅ liftedDecode c)
    (d : liftedDecode b ≅ liftedDecode c) (q : Term (paths a b)) : Term (paths c c) :=
  homogeneousConcat (SmallUniverse.filling Ξ) (SmallUniverse.filling_lawful Ξ) (first (a := a) (b := b) (c := c) e q) (isoPath (a := b) (b := c) d)
theorem iso_transport {S : Type (u+1)} (j : liftedDecode b ≅ constantFamily Ξ S)
    (e : liftedDecode a ≅ liftedDecode b) : pathToMap (isoPath (a := a) (b := b) e) = e.hom :=
  (ClassifierComparison.NativeNerve.maps_equal_of_homotopy j _ _ (uaMapHomotopy a b e.hom (isoWitness (a := a) (b := b) e))).symm
theorem reverse_right {S : Type (u+1)} (j : liftedDecode b ≅ constantFamily Ξ S)
    (e : liftedDecode a ≅ liftedDecode b) : pathToMap (reversed (a := a) (b := b) e) ≫ e.hom = 𝟙 _ := by
  let R := Coded.reverseMapRight (a := a) (b := b) (SmallUniverse.filling Ξ)
    (SmallUniverse.filling_lawful Ξ) (isoPath (a := a) (b := b) e)
  have h := ClassifierComparison.NativeNerve.maps_equal_of_homotopy j _ _ (MapPath.pointwise R)
  change pathToMap (reversed (a := a) (b := b) e) ≫
    pathToMap (isoPath (a := a) (b := b) e) = 𝟙 _ at h
  rw [iso_transport (a := a) (b := b) j e] at h
  exact h
theorem reversed_transport {S : Type (u+1)} (j : liftedDecode b ≅ constantFamily Ξ S)
    (e : liftedDecode a ≅ liftedDecode b) : pathToMap (reversed (a := a) (b := b) e) = e.inv := by
  apply (cancel_mono e.hom).1
  exact (reverse_right (a := a) (b := b) j e).trans e.inv_hom_id.symm
theorem adjusted_transport {S : Type (u+1)} (j : liftedDecode c ≅ constantFamily Ξ S)
    (e : liftedDecode a ≅ liftedDecode c) (d : liftedDecode b ≅ liftedDecode c)
    (q : Term (paths a b)) : pathToMap (adjusted (a := a) (b := b) (c := c) e d q) = (e.inv ≫ pathToMap q) ≫ d.hom := by
  have hf := ClassifierComparison.NativeNerve.maps_equal_of_homotopy (d ≪≫ j) _ _
    (concatMapHomotopy (SmallUniverse.filling Ξ) (SmallUniverse.filling_lawful Ξ) (reversed (a := a) (b := c) e) q)
  have ha := ClassifierComparison.NativeNerve.maps_equal_of_homotopy j _ _
    (concatMapHomotopy (SmallUniverse.filling Ξ) (SmallUniverse.filling_lawful Ξ) (first (a := a) (b := b) (c := c) e q) (isoPath (a := b) (b := c) d))
  change pathToMap (first (a := a) (b := b) (c := c) e q) = _ at hf
  change pathToMap (adjusted (a := a) (b := b) (c := c) e d q) = _ at ha
  rw [ha, hf, reversed_transport (a := a) (b := c) j e, iso_transport (a := b) (b := c) j d]
noncomputable def selectedComparison {S : Type (u+1)} (j : liftedDecode c ≅ constantFamily Ξ S)
    (e : liftedDecode a ≅ liftedDecode c) (d : liftedDecode b ≅ liftedDecode c)
    (q : Term (paths a b)) (f : liftedDecode c ⟶ liftedDecode c) (E : HomotopyEquivalence f)
    (h : (e.inv ≫ pathToMap q) ≫ d.hom = f) :
    Term (homogeneousPath (paths c c) (ua c c f E) (adjusted (a := a) (b := b) (c := c) e d q)) := by
  apply uaOfTransportHomotopy c c f E (adjusted (a := a) (b := b) (c := c) e d q)
  rw [adjusted_transport (a := a) (b := b) (c := c) j e d q, h]
  exact homogeneousRefl _
end Examples.RestrictedIntegerComparison.EndpointAdjustment

set_option autoImplicit false
namespace Examples.RestrictedIntegerComparison
open CategoryTheory SquareKit.Cubical Cartesian SmallUniverse NativeUnivalence
variable {Γ : Presheaf.Context.{1}}
noncomputable def adjustedPath : Term (paths (targetAdmission (Γ := Γ)).code targetAdmission.code) :=
  EndpointAdjustment.adjusted (a := endpointCode false) (b := endpointCode true)
    (c := targetAdmission.code) (endpointIso false) (endpointIso true) classifiedPath

theorem adjusted_transport : pathToMap (adjustedPath (Γ := Γ)) = targetShift.hom := by
  rw [adjustedPath, EndpointAdjustment.adjusted_transport targetAdmission.decoding,
    Category.assoc, classified_transport, Iso.inv_hom_id_assoc]

noncomputable def selectedComparison : Term (homogeneousPath
    (paths (targetAdmission (Γ := Γ)).code targetAdmission.code)
    (ua targetAdmission.code targetAdmission.code targetShift.hom targetWitness) adjustedPath) :=
  EndpointAdjustment.selectedComparison (a := endpointCode false) (b := endpointCode true)
    (c := targetAdmission.code) targetAdmission.decoding (endpointIso false) (endpointIso true)
    classifiedPath targetShift.hom targetWitness (by
      rw [Category.assoc, classified_transport, Iso.inv_hom_id_assoc])

noncomputable def wholeComparison : Term (homogeneousPath
    (paths (targetAdmission (Γ := Γ)).code targetAdmission.code)
    adjustedPath (ua targetAdmission.code targetAdmission.code targetShift.hom targetWitness)) :=
  homogeneousReverse (pathsFilling targetAdmission.code targetAdmission.code)
    (pathsFilling_lawful targetAdmission.code targetAdmission.code) selectedComparison

theorem adjusted_complete :
    (⟨pathToMap (adjustedPath (Γ := Γ)), pathToEquivalence adjustedPath⟩ :
      Σ f : liftedDecode targetAdmission.code ⟶ liftedDecode targetAdmission.code, HomotopyEquivalence f) =
      ⟨targetShift.hom, targetWitness⟩ :=
  ClassifierComparison.DiscreteRecords.record_eq_iso targetAdmission.decoding targetShift
    (NativeDecode.filling targetAdmission.code) (NativeDecode.filling_lawful targetAdmission.code)
    ⟨pathToMap adjustedPath, pathToEquivalence adjustedPath⟩ adjusted_transport
end Examples.RestrictedIntegerComparison

set_option autoImplicit false
namespace Examples.RestrictedIntegerComparison.EndpointAdjustment
open CategoryTheory SquareKit.Cubical.Cartesian SmallUniverse NativeUnivalence
open StructureIdentity.Coherence
universe u
variable {Ξ Ω : Context.{u+1}} {a b c : Ξ ⟶ smallFamilyCodes.{u}}
theorem isoWitness_reindex (e : liftedDecode a ≅ liftedDecode b) (σ : Ω ⟶ Ξ) :
    (isoWitness (a := a) (b := b) e).reindex σ =
      isoWitness (a := σ ≫ a) (b := σ ≫ b) (Functor.isoWhiskerLeft σ.mapElements e) := by
  exact HomotopyEquivalence.ofIso_reindex e (NativeDecode.filling b) (NativeDecode.filling_lawful b) σ

theorem isoPath_reindex (e : liftedDecode a ≅ liftedDecode b) (σ : Ω ⟶ Ξ) :
    NativeUnivalence.reindexPath (isoPath (a := a) (b := b) e) σ =
      isoPath (a := σ ≫ a) (b := σ ≫ b) (Functor.isoWhiskerLeft σ.mapElements e) := by
  rw [isoPath, NativeUnivalence.ua_reindex, isoWitness_reindex]
  rfl

theorem reversed_reindex (e : liftedDecode a ≅ liftedDecode b) (σ : Ω ⟶ Ξ) :
    NativeUnivalence.reindexPath (reversed (a := a) (b := b) e) σ =
      reversed (a := σ ≫ a) (b := σ ≫ b) (Functor.isoWhiskerLeft σ.mapElements e) := by
  change homogeneousReindex (reversed (a := a) (b := b) e) σ = _
  rw [reversed, reverse_reindex]
  change homogeneousReverse (SmallUniverse.filling Ω) (SmallUniverse.filling_lawful Ω)
    (NativeUnivalence.reindexPath (isoPath (a := a) (b := b) e) σ) = _
  rw [isoPath_reindex]
  rfl

theorem adjusted_reindex (e : liftedDecode a ≅ liftedDecode c)
    (d : liftedDecode b ≅ liftedDecode c) (q : Term (paths a b)) (σ : Ω ⟶ Ξ) :
    NativeUnivalence.reindexPath (adjusted (a := a) (b := b) (c := c) e d q) σ =
      adjusted (a := σ ≫ a) (b := σ ≫ b) (c := σ ≫ c)
        (Functor.isoWhiskerLeft σ.mapElements e) (Functor.isoWhiskerLeft σ.mapElements d)
        (NativeUnivalence.reindexPath q σ) := by
  change homogeneousReindex (adjusted (a := a) (b := b) (c := c) e d q) σ = _
  rw [adjusted, homogeneousConcat_reindex, first, homogeneousConcat_reindex]
  change homogeneousConcat (SmallUniverse.filling Ω) (SmallUniverse.filling_lawful Ω)
    (homogeneousConcat (SmallUniverse.filling Ω) (SmallUniverse.filling_lawful Ω)
      (NativeUnivalence.reindexPath (reversed (a := a) (b := c) e) σ)
      (NativeUnivalence.reindexPath q σ))
    (NativeUnivalence.reindexPath (isoPath (a := b) (b := c) d) σ) = _
  rw [reversed_reindex, isoPath_reindex]
  rfl
end Examples.RestrictedIntegerComparison.EndpointAdjustment

set_option autoImplicit false
set_option warningAsError true
namespace Examples.RestrictedIntegerComparison
open CategoryTheory SquareKit.Cubical Cartesian SmallUniverse NativeUnivalence
variable {Γ : Presheaf.Context.{1}} {Ω : Cartesian.Context.{1}}
noncomputable def reindexedAdmission (σ : Ω ⟶ restrict Γ) :=
  (admittedInteger (Γ := Γ)).reindex (intervalSub σ)
noncomputable def rebuiltAdjusted (σ : Ω ⟶ restrict Γ) :=
  EndpointAdjustment.adjusted (a := σ ≫ endpointCode false) (b := σ ≫ endpointCode true)
    (c := σ ≫ targetAdmission.code)
    (Functor.isoWhiskerLeft σ.mapElements (endpointIso false))
    (Functor.isoWhiskerLeft σ.mapElements (endpointIso true))
    (reindexedAdmission σ).codePath

theorem adjusted_reindex_actual (σ : Ω ⟶ restrict Γ) :
    NativeUnivalence.reindexPath adjustedPath σ = rebuiltAdjusted σ := by
  exact EndpointAdjustment.adjusted_reindex (endpointIso false) (endpointIso true) classifiedPath σ

noncomputable def rebuiltTargetShift (σ : Ω ⟶ restrict Γ) :=
  Examples.NativeStructureCoherence.Cartesian.shift (targetAdmission.reindex σ) 1
noncomputable def rebuiltTargetWitness (σ : Ω ⟶ restrict Γ) :=
  (Examples.NativeStructureCoherence.Cartesian.move (targetAdmission.reindex σ) 0 1).witness

theorem targetShift_reindex (σ : Ω ⟶ restrict Γ) :
    Functor.isoWhiskerLeft σ.mapElements targetShift = rebuiltTargetShift σ := rfl

theorem targetWitness_reindex (σ : Ω ⟶ restrict Γ) :
    targetWitness.reindex σ = rebuiltTargetWitness σ := by
  exact HomotopyEquivalence.ofIso_reindex targetShift
    (NativeDecode.filling targetAdmission.code) (NativeDecode.filling_lawful _) σ

noncomputable def rebuiltSelectedPath (σ : Ω ⟶ restrict Γ) :=
  ua (σ ≫ targetAdmission.code) (σ ≫ targetAdmission.code)
    (rebuiltTargetShift σ).hom (rebuiltTargetWitness σ)

theorem selected_reindex_actual (σ : Ω ⟶ restrict Γ) :
    NativeUnivalence.reindexPath
      (ua targetAdmission.code targetAdmission.code targetShift.hom targetWitness) σ =
      rebuiltSelectedPath σ := by
  have h := NativeUnivalence.ua_reindex targetAdmission.code targetAdmission.code
    targetShift.hom targetWitness σ
  exact h.trans (congrArg (ua (σ ≫ targetAdmission.code) (σ ≫ targetAdmission.code)
    (rebuiltTargetShift σ).hom) (targetWitness_reindex σ))

noncomputable def rebuiltWholeComparison (σ : Ω ⟶ restrict Γ) :
    Term (homogeneousPath (paths (σ ≫ targetAdmission.code) (σ ≫ targetAdmission.code))
      (rebuiltAdjusted σ) (rebuiltSelectedPath σ)) := by
  have h := homogeneousPathMap
    (EquivalenceFamilies.homogeneousReindexIso (SmallUniverse.family (restrict Γ))
      (SmallUniverse.term targetAdmission.code) (SmallUniverse.term targetAdmission.code) σ).hom
    (homogeneousReindex wholeComparison σ)
  change Term (homogeneousPath (paths (σ ≫ targetAdmission.code) (σ ≫ targetAdmission.code))
    (NativeUnivalence.reindexPath adjustedPath σ)
    (NativeUnivalence.reindexPath
      (ua targetAdmission.code targetAdmission.code targetShift.hom targetWitness) σ)) at h
  rw [adjusted_reindex_actual, selected_reindex_actual] at h
  exact h

theorem rebuilt_complete (σ : Ω ⟶ restrict Γ) :
    (⟨pathToMap (rebuiltAdjusted σ), pathToEquivalence (rebuiltAdjusted σ)⟩ :
      Σ f : liftedDecode (σ ≫ targetAdmission.code) ⟶ liftedDecode (σ ≫ targetAdmission.code),
        HomotopyEquivalence f) = ⟨(rebuiltTargetShift σ).hom, rebuiltTargetWitness σ⟩ := by
  have hn : reindexRecord
      ⟨pathToMap adjustedPath, pathToEquivalence adjustedPath⟩ σ =
      ⟨pathToMap (NativeUnivalence.reindexPath adjustedPath σ),
        pathToEquivalence (NativeUnivalence.reindexPath adjustedPath σ)⟩ :=
    Sigma.ext (pathToMap_reindex adjustedPath σ) (pathToEquivalence_reindex adjustedPath σ)
  rw [adjusted_complete] at hn
  rw [← adjusted_reindex_actual]
  exact hn.symm.trans (Sigma.ext rfl (heq_of_eq (targetWitness_reindex σ)))

theorem adjusted_point (n : ℤ) :
    Term.map (pathToMap (adjustedPath (Γ := Γ)))
      (Examples.NativeStructureCoherence.Cartesian.point targetAdmission n) =
      Examples.NativeStructureCoherence.Cartesian.point targetAdmission (n + 1) := by
  rw [adjusted_transport]
  exact Examples.NativeStructureCoherence.Cartesian.shift_point targetAdmission n 1

theorem adjusted_nonidentity (x : (restrict Γ).Elements) :
    pathToMap (adjustedPath (Γ := Γ)) ≠ 𝟙 _ := by
  intro h
  have hp := adjusted_point (Γ := Γ) 0
  rw [h] at hp
  have he := congrArg (fun t => (targetAdmission (Γ := Γ)).decoding.hom.app x (t.val x)) hp
  change (targetAdmission (Γ := Γ)).decoding.hom.app x
    ((targetAdmission (Γ := Γ)).decoding.inv.app x (ULift.up (0 : ℤ))) =
    (targetAdmission (Γ := Γ)).decoding.hom.app x
    ((targetAdmission (Γ := Γ)).decoding.inv.app x (ULift.up (0 + 1 : ℤ))) at he
  rw [targetAdmission.decoding.inv_hom_id_app_apply,
    targetAdmission.decoding.inv_hom_id_app_apply] at he
  have hz : (0 : ℤ) = 1 := congrArg ULift.down he
  exact Int.zero_ne_one hz

theorem interval_projection_noninjective :
    ¬ Function.Injective ((projection (interval Γ₀)).app (.op ⟨0⟩)) := by
  intro h
  have e := h (a₁ := ⟨PUnit.unit, ⟨fun _ => Dim.endpoint false⟩⟩)
    (a₂ := ⟨PUnit.unit, ⟨fun _ => Dim.endpoint true⟩⟩) rfl
  have he := eq_of_heq (Sigma.mk.inj e).2
  have hd := congrArg (fun z => z.down 0) he
  cases hd
end Examples.RestrictedIntegerComparison

set_option autoImplicit false
set_option warningAsError true
namespace Examples.RestrictedIntegerComparison
open CategoryTheory SquareKit.Cubical Cartesian SmallUniverse NativeUnivalence
variable {Γ : Presheaf.Context.{1}} {Ω : Cartesian.Context.{1}}
theorem reindexed_code (σ : Ω ⟶ restrict Γ) :
    (reindexedAdmission σ).code = intervalSub σ ≫ admittedInteger.code := rfl
theorem reindexed_decoder (σ : Ω ⟶ restrict Γ) :
    (reindexedAdmission σ).decoding =
      Functor.isoWhiskerLeft (intervalSub σ).mapElements admittedInteger.decoding := rfl
theorem reindexed_filling (σ : Ω ⟶ restrict Γ) :
    (reindexedAdmission σ).filling = admittedInteger.filling.reindex (intervalSub σ) := rfl

noncomputable def intervalWholeComparison :
    Term (homogeneousPath
      (paths (projection (interval (restrict Γ)) ≫ targetAdmission.code)
        (projection (interval (restrict Γ)) ≫ targetAdmission.code))
      (rebuiltAdjusted (projection (interval (restrict Γ))))
      (rebuiltSelectedPath (projection (interval (restrict Γ))))) :=
  rebuiltWholeComparison (projection (interval (restrict Γ)))

theorem interval_complete :
    (⟨pathToMap (rebuiltAdjusted (projection (interval (restrict Γ)))),
      pathToEquivalence (rebuiltAdjusted (projection (interval (restrict Γ))))⟩ :
      Σ f : liftedDecode (projection (interval (restrict Γ)) ≫ targetAdmission.code) ⟶
        liftedDecode (projection (interval (restrict Γ)) ≫ targetAdmission.code),
        HomotopyEquivalence f) =
      ⟨(rebuiltTargetShift (projection (interval (restrict Γ)))).hom,
        rebuiltTargetWitness (projection (interval (restrict Γ)))⟩ :=
  rebuilt_complete _

theorem terminal_adjusted_nonidentity :
    pathToMap (adjustedPath (Γ := terminal)) ≠ 𝟙 _ :=
  adjusted_nonidentity (Γ₀.elementsMk (.op ⟨0⟩) PUnit.unit)
end Examples.RestrictedIntegerComparison
