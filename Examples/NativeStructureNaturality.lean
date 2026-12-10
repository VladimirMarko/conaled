import SquareKit.Internal.Cubical.NativeStructureMapNaturality
import SquareKit.Internal.Cubical.CartesianNativeStructureMapNaturality
import Examples.NativeStructureIdentity
import Examples.NativeStructureNaturality.ObservationTrial

/-! Admitted Boolean swaps with a changed target point in both native models.
A named input package prevents elaboration from expanding the selected admission
and contraction data at each use. Its constructor supplies every field. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace Examples.NativeStructureNaturality.Original
open CategoryTheory SquareKit.Cubical.Presheaf SmallUniverse
open Examples.NativeStructureIdentity.Presheaf
structure Input (Γ : Context.{1}) where
  code : Γ ⟶ smallFamilyCodes.{0}
  map : liftedDecode code ⟶ liftedDecode code
  witness : HomotopyEquivalence map
  source : Term (liftedDecode code)
  target : Term (liftedDecode code)
  preservation : Term (homogeneousPath (liftedDecode code) (Term.map map source) target)
noncomputable def fromAdmission {Γ : Context.{1}}
    (A : SmallUniverse.LargeConstructors.Result
      (Examples.NativeStructureDescriptions.Presheaf.boolCarrier (Γ := Γ))) : Input Γ :=
  let e := codedSwap A
  let E := HomotopyEquivalence.ofIso e
  ⟨A.code,e.hom,E,codedFalse A,codedTrue A,homogeneousRefl (codedTrue A)⟩
noncomputable def input (Γ : Context.{1}) : Input Γ :=
  fromAdmission (boolAdmission (Γ := Γ))
attribute [local irreducible] input
variable {Γ Δ : Context.{1}} (σ : Δ ⟶ Γ)
noncomputable def naturality :
    StructureMapNaturality.Naturality (input Γ).code (input Γ).map (input Γ).witness
      (input Γ).source (input Γ).target (input Γ).preservation σ :=
  StructureMapNaturality.naturality (input Γ).code (input Γ).map (input Γ).witness
      (input Γ).source (input Γ).target (input Γ).preservation σ

/-- Substitute along the interval projection without rebuilding the admission. -/
noncomputable def alongInterval (Γ : Context.{1}) :
    StructureMapNaturality.Naturality (input Γ).code (input Γ).map (input Γ).witness
      (input Γ).source (input Γ).target (input Γ).preservation (projection (interval Γ)) :=
  naturality (projection (interval Γ))

/-- The selected input still contains its complete original carrier witness. -/
theorem selected_record (Γ : Context.{1}) :
    (EquivalenceFamilies.equivSections _ _).symm
      (sigmaFst (StructureMapNaturality.structured (input Γ).code (input Γ).map
        (input Γ).witness (input Γ).source (input Γ).target (input Γ).preservation)) =
      ⟨(input Γ).map,(input Γ).witness⟩ :=
  StructureMapNaturality.structured_record _ _ _ _ _ _
end Examples.NativeStructureNaturality.Original

namespace Examples.NativeStructureNaturality.Cartesian
open CategoryTheory SquareKit.Cubical.Cartesian SmallUniverse
open Examples.NativeStructureIdentity.Cartesian
structure Input (Γ : Context.{1}) where
  code : Γ ⟶ smallFamilyCodes.{0}
  map : liftedDecode code ⟶ liftedDecode code
  witness : HomotopyEquivalence map
  source : Term (liftedDecode code)
  target : Term (liftedDecode code)
  preservation : Term (homogeneousPath (liftedDecode code) (Term.map map source) target)
noncomputable def fromAdmission {Γ : Context.{1}}
    (A : SmallUniverse.LargeConstructors.Result
      (Examples.NativeStructureDescriptions.Cartesian.boolCarrier (Γ := Γ))) : Input Γ :=
  let e := codedSwap A
  let E := HomotopyEquivalence.ofIso e (SmallUniverse.NativeDecode.filling A.code) (SmallUniverse.NativeDecode.filling_lawful A.code)
  ⟨A.code,e.hom,E,codedFalse A,codedTrue A,homogeneousRefl (codedTrue A)⟩
noncomputable def input (Γ : Context.{1}) : Input Γ :=
  fromAdmission (boolAdmission (Γ := Γ))
attribute [local irreducible] input
variable {Γ Δ : Context.{1}} (σ : Δ ⟶ Γ)
noncomputable def naturality :
    StructureMapNaturality.Naturality (input Γ).code (input Γ).map (input Γ).witness
      (input Γ).source (input Γ).target (input Γ).preservation σ :=
  StructureMapNaturality.naturality (input Γ).code (input Γ).map (input Γ).witness
      (input Γ).source (input Γ).target (input Γ).preservation σ

/-- Substitute along the interval projection without rebuilding the admission. -/
noncomputable def alongInterval (Γ : Context.{1}) :
    StructureMapNaturality.Naturality (input Γ).code (input Γ).map (input Γ).witness
      (input Γ).source (input Γ).target (input Γ).preservation (projection (interval Γ)) :=
  naturality (projection (interval Γ))

/-- The selected input still contains its complete original carrier witness. -/
theorem selected_record (Γ : Context.{1}) :
    (EquivalenceFamilies.equivSections _ _).symm
      (sigmaFst (StructureMapNaturality.structured (input Γ).code (input Γ).map
        (input Γ).witness (input Γ).source (input Γ).target (input Γ).preservation)) =
      ⟨(input Γ).map,(input Γ).witness⟩ :=
  StructureMapNaturality.structured_record _ _ _ _ _ _
end Examples.NativeStructureNaturality.Cartesian


namespace Examples.NativeStructureNaturality.Original
open CategoryTheory SquareKit.Cubical.Presheaf SmallUniverse
open Examples.NativeStructureIdentity.Presheaf
variable {Γ : Context.{1}}
variable (A : SmallUniverse.LargeConstructors.Result
  (Examples.NativeStructureDescriptions.Presheaf.boolCarrier (Γ := Γ)))
theorem source_read (x : Γ.Elements) :
    (A.decoding.hom.app x ((fromAdmission A).source.val x)).down = false :=
  codedFalse_read A x
theorem target_read (x : Γ.Elements) :
    (A.decoding.hom.app x ((fromAdmission A).target.val x)).down = true :=
  codedTrue_read A x
theorem rejects_unchanged_target (x : Γ.Elements) : ¬ Nonempty (Term
    (homogeneousPath (liftedDecode (fromAdmission A).code)
      (Term.map (fromAdmission A).map (fromAdmission A).source) (fromAdmission A).source)) :=
  codedSwap_rejects_unchanged A x

theorem map_nonidentity (x : Γ.Elements) : (fromAdmission A).map ≠ 𝟙 _ := by
  intro h
  apply rejects_unchanged_target A x
  refine ⟨?_⟩
  rw [h]
  exact homogeneousRefl _
theorem witness_eq : (fromAdmission A).witness = HomotopyEquivalence.ofIso (codedSwap A) := rfl
end Examples.NativeStructureNaturality.Original

namespace Examples.NativeStructureNaturality.Cartesian
open CategoryTheory SquareKit.Cubical.Cartesian SmallUniverse
open Examples.NativeStructureIdentity.Cartesian
variable {Γ : Context.{1}}
variable (A : SmallUniverse.LargeConstructors.Result
  (Examples.NativeStructureDescriptions.Cartesian.boolCarrier (Γ := Γ)))
theorem source_read (x : Γ.Elements) :
    (A.decoding.hom.app x ((fromAdmission A).source.val x)).down = false :=
  codedFalse_read A x
theorem target_read (x : Γ.Elements) :
    (A.decoding.hom.app x ((fromAdmission A).target.val x)).down = true :=
  codedTrue_read A x
theorem rejects_unchanged_target (x : Γ.Elements) : ¬ Nonempty (Term
    (homogeneousPath (liftedDecode (fromAdmission A).code)
      (Term.map (fromAdmission A).map (fromAdmission A).source) (fromAdmission A).source)) :=
  codedSwap_rejects_unchanged A x

theorem map_nonidentity (x : Γ.Elements) : (fromAdmission A).map ≠ 𝟙 _ := by
  intro h
  apply rejects_unchanged_target A x
  refine ⟨?_⟩
  rw [h]
  exact homogeneousRefl _
theorem witness_eq : (fromAdmission A).witness = HomotopyEquivalence.ofIso (codedSwap A) (SmallUniverse.NativeDecode.filling A.code) (SmallUniverse.NativeDecode.filling_lawful A.code) := rfl
end Examples.NativeStructureNaturality.Cartesian
