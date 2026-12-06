import Examples.RestrictedGroupNerveNaturality.Original.FieldMapCharts
import Examples.RestrictedGroupNerveNaturality.Original.SeedMaps

section NativeChartSeed
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryChartSeed
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryFieldsFamily RecoveryCanonicalInputs RecoveryIdentityFields
universe u
attribute [local irreducible] fieldsFromLoop fieldsReindexIso
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def chartPathCore := RecoverySeedMaps.mapPathEndpointsSeed
  (A := reindex (Γ := pointContext a) (identityFieldPath .carrier a s) (delta a σ))
  (B := nativeFields (σ ≫ a) (s.reindex σ)) _ _ (rawChartMaps a s σ)
noncomputable def chartMapsCore := chartPathCore a s σ (oldMap a s σ) (newMap a s σ)
noncomputable def chartOldCore := chartMapsCore a s σ (rawOldMap_eq a s σ)
noncomputable def chartMaps := chartOldCore a s σ (rawNewMap_eq a s σ)
end SquareKit.Cubical.Presheaf.RecoveryChartSeed

end NativeChartSeed
