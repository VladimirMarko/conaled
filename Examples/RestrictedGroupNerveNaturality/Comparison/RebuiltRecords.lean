import Examples.RestrictedGroupNerveNaturality.Comparison.WitnessPaths

/-! Comparison of independently rebuilt complete pointed records. -/

section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace Examples.RestrictedGroupNerveComparison.TargetRecordExpandedCore
open CategoryTheory SquareKit.Cubical
variable (G : Type) [Group G] (Γ : Presheaf.Context.{0}) (e : G ≃* G)
  (E D : Cartesian.HomotopyEquivalence (targetAut G Γ e).hom) (g : G)
noncomputable def comparison :=
  PointedWitnessPath.native
    (A := (targetCode G Γ).mapElements ⋙ (Cartesian.universalDecode ⋙ CategoryTheory.uliftFunctor.{1,0}))
    (B := (targetCode G Γ).mapElements ⋙ (Cartesian.universalDecode ⋙ CategoryTheory.uliftFunctor.{1,0}))
    (Pointed.targetPoint G Γ) (Pointed.targetPoint G Γ) (targetAut G Γ e).hom
    (Cartesian.SmallUniverse.NativeDecode.filling (targetCode G Γ))
    (Cartesian.SmallUniverse.NativeDecode.filling_lawful (targetCode G Γ))
    (Cartesian.SmallUniverse.NativeDecode.filling (targetCode G Γ))
    (Cartesian.SmallUniverse.NativeDecode.filling_lawful (targetCode G Γ)) E D
    (Pointed.targetPreservationTerm G Γ e g)
end Examples.RestrictedGroupNerveComparison.TargetRecordExpandedCore
end

section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace Examples.RestrictedGroupNerveComparison.TargetRecordBridge
open CategoryTheory SquareKit.Cubical
variable (G : Type) [Group G] (Γ : Presheaf.Context.{0}) (e : G ≃* G)
  (E : Cartesian.HomotopyEquivalence (targetAut G Γ e).hom) (g : G)
theorem endpoint_eq :
    Pointed.Correction.FullPointed.endpoint
      (A := (targetCode G Γ).mapElements ⋙ (Cartesian.universalDecode ⋙ CategoryTheory.uliftFunctor.{1,0}))
      (B := (targetCode G Γ).mapElements ⋙ (Cartesian.universalDecode ⋙ CategoryTheory.uliftFunctor.{1,0}))
      (Pointed.targetPoint G Γ) (Pointed.targetPoint G Γ) (targetAut G Γ e).hom E
      (Pointed.targetPreservationTerm G Γ e g) = Pointed.targetStructured G Γ e E g := rfl
end Examples.RestrictedGroupNerveComparison.TargetRecordBridge
end

section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace Examples.RestrictedGroupNerveComparison.TargetRecordBridge
open CategoryTheory SquareKit.Cubical
variable (G : Type) [Group G] (Γ : Presheaf.Context.{0}) (e : G ≃* G)
  (E D : Cartesian.HomotopyEquivalence (targetAut G Γ e).hom) (g : G)
noncomputable def comparison :
    Cartesian.Term (Cartesian.homogeneousPath
      (Cartesian.StructureIdentity.Native.equivalences .carrier (Pointed.targetPoint G Γ) (Pointed.targetPoint G Γ))
      (Pointed.targetStructured G Γ e E g) (Pointed.targetStructured G Γ e D g)) :=
  Cartesian.Term.map (Cartesian.PathMapCoherence.endpointIso
    (endpoint_eq G Γ e E g) (endpoint_eq G Γ e D g)).hom
    (TargetRecordExpandedCore.comparison G Γ e E D g)
end Examples.RestrictedGroupNerveComparison.TargetRecordBridge
end

section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace Examples.RestrictedGroupNerveComparison.RebuiltRecordBridge
open CategoryTheory SquareKit.Cubical
variable (G : Type) [Group G] {Γ Δ : Presheaf.Context.{0}} (σ : Δ ⟶ Γ)
  (e : G ≃* G) (E : Presheaf.HomotopyEquivalence (sourceAut G Γ e).hom) (g : G)
noncomputable def comparison :
    Cartesian.Term (Cartesian.homogeneousPath
      (Cartesian.StructureIdentity.Native.equivalences .carrier (Pointed.targetPoint G Δ) (Pointed.targetPoint G Δ))
      (Pointed.targetStructured G Δ e (alignedWitness G Δ e (RebuiltRepresentation.sourceWitness G σ e E)) g)
      (Pointed.targetStructured G Δ e (RebuiltRepresentation.targetWitness G σ e (alignedWitness G Γ e E)) g)) :=
  TargetRecordBridge.comparison G Δ e
    (alignedWitness G Δ e (RebuiltRepresentation.sourceWitness G σ e E))
    (RebuiltRepresentation.targetWitness G σ e (alignedWitness G Γ e E)) g
noncomputable def forwardComparison :=
  Cartesian.homogeneousPathMap (StructuredPathComparison.targetForward G Δ) (comparison G σ e E g)
end Examples.RestrictedGroupNerveComparison.RebuiltRecordBridge
end
