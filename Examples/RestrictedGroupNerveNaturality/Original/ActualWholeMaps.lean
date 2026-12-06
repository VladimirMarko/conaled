import Examples.RestrictedGroupNerveNaturality.Original.WholeMaps
import Examples.RestrictedGroupNerveNaturality.Original.WholePreservation

section ActualWholeMaps
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryActualWholeMaps
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryPointedFields RecoveryActualPreservation RecoveryActualWhole
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ) (s : Term (liftedDecode a))
noncomputable def fromRecords := RecoveryWholeMaps.fromRecords
  (oldPreservationRecord a s σ) (newPreservationRecord a s σ) (newReconstruction a σ s)
  (oldWholeMap a σ s) (newWholeMap a σ s) (old_whole_map a σ s) (new_whole_map a σ s)
noncomputable def fromSeed
    (H : Term (homogeneousPath (reindex (mapMotive (σ ≫ a) (Term.reindex s σ))
      (pair (𝟙 Δ) (carrierPoint (σ ≫ a)))) (mappedSeed a s σ) (seed (σ ≫ a) (Term.reindex s σ)))) :=
  fromRecords a σ s (seedContract a s σ H)
end SquareKit.Cubical.Presheaf.RecoveryActualWholeMaps

end ActualWholeMaps

section ActualWholeAtSub
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryActualWholeMaps
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryPointedFields RecoveryActualPreservation RecoveryActualWhole
universe u
variable {Γ Δ Ω : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ) (s : Term (liftedDecode a))
noncomputable def atSub
    (H : Term (homogeneousPath (reindex (mapMotive (σ ≫ a) (Term.reindex s σ))
      (pair (𝟙 Δ) (carrierPoint (σ ≫ a)))) (mappedSeed a s σ) (seed (σ ≫ a) (Term.reindex s σ))))
    (τ : Ω ⟶ total (reindex (targetData .carrier a) (RecoverySIPData.oldSub a σ)))
    (x : Term (reindex (reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ))
      (newFields a σ)) τ)) :=
  RecoveryWholeMaps.applyAtSub (oldWholeMap a σ s) (newWholeMap a σ s) (fromSeed a σ s H) τ x
end SquareKit.Cubical.Presheaf.RecoveryActualWholeMaps

end ActualWholeAtSub
