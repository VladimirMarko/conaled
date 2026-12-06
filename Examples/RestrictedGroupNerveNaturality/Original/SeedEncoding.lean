import Examples.RestrictedGroupNerveNaturality.Original.MapEvaluation
import Examples.RestrictedGroupNerveNaturality.Original.PreservationRecords

section SeedEncodingPath
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySeedEncoding
open CategoryTheory EquivalenceFamilies RecoveryEquivalenceMapPart
universe u
variable {Γ : Context.{u}} {D : Family Γ} (a : Term D) (T : Family (total D))
  (R Q : Family (total T))
  (f g : reindex R (liftSub T (pair (𝟙 Γ) a)) ⟶ reindex Q (liftSub T (pair (𝟙 Γ) a)))
noncomputable def fromMaps
    (H : Term (homogeneousPath (maps (reindex R (liftSub T (pair (𝟙 Γ) a)))
      (reindex Q (liftSub T (pair (𝟙 Γ) a)))) (encodeMap f) (encodeMap g))) :
    Term (homogeneousPath (reindex (pi T (maps R Q)) (pair (𝟙 Γ) a))
      (mapSeed a T R Q f) (mapSeed a T R Q g)) :=
  homogeneousPathMap (piReindexIso T (maps R Q) (pair (𝟙 Γ) a)).inv
    (RecoveryRightInput.lamPath (homogeneousPathMap
      (piReindexIso R (reindex Q (projection R)) (liftSub T (pair (𝟙 Γ) a))).inv H))
end SquareKit.Cubical.Presheaf.RecoverySeedEncoding

end SeedEncodingPath

section SeedEncodingNormalization
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySeedEncoding
open CategoryTheory EquivalenceFamilies RecoveryEquivalenceMapPart
universe u
variable {Γ : Context.{u}} {D : Family Γ} (a : Term D) (T : Family (total D))
  (R Q : Family (total T))
  (f : reindex R (liftSub T (pair (𝟙 Γ) a)) ⟶ reindex Q (liftSub T (pair (𝟙 Γ) a)))
theorem seed_pi : Term.map (piReindexIso T (maps R Q) (pair (𝟙 Γ) a)).hom (mapSeed a T R Q f) =
    lam (mapReindexSections R Q (liftSub T (pair (𝟙 Γ) a)) f) :=
  Term.map_iso_roundtrip (piReindexIso T (maps R Q) (pair (𝟙 Γ) a)).symm _
theorem encoded_map :
    Term.map (RecoveryMapFamilySubstitution.mapsIso (A := R) (B := Q) (liftSub T (pair (𝟙 Γ) a))).hom
      (mapReindexSections R Q (liftSub T (pair (𝟙 Γ) a)) f) = encodeMap f :=
  Term.map_iso_roundtrip (piReindexIso R (reindex Q (projection R)) (liftSub T (pair (𝟙 Γ) a))).symm _
theorem seed_normalized :
    Term.map (RecoveryPiMapsSubstitution.comparison T R Q (pair (𝟙 Γ) a)).hom (mapSeed a T R Q f) =
      lam (encodeMap f) := by
  have h := congrArg (Term.map (piSecondIso (reindex T (pair (𝟙 Γ) a))
    (RecoveryMapFamilySubstitution.mapsIso (A := R) (B := Q) (liftSub T (pair (𝟙 Γ) a)))).hom)
    (seed_pi a T R Q f)
  exact h.trans (congrArg lam (encoded_map a T R Q f))
end SquareKit.Cubical.Presheaf.RecoverySeedEncoding

end SeedEncodingNormalization
