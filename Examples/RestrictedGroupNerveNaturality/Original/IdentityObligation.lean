import SquareKit.Internal.Cubical.StructureMapNaturality.Substitution

section Seed
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.SeedProbe
open CategoryTheory SmallUniverse SmallUniverse.NativeUnivalence
universe u
attribute [local irreducible] uaIdentity
variable {Γ Δ Θ : Context.{u+1}} {a b : Γ ⟶ smallFamilyCodes.{u}}
    {p q : Term (paths a b)}
def reverseRestrict (h : Term (homogeneousPath (paths a b) p q)) (σ : Δ ⟶ Γ) :=
  homogeneousReverse (reindexComparison h σ)
theorem reverseRestrict_comp (h : Term (homogeneousPath (paths a b) p q))
    (σ : Δ ⟶ Γ) (τ : Θ ⟶ Δ) :
    reindexComparison (reverseRestrict h σ) τ = reverseRestrict h (τ ≫ σ) := rfl
variable (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ) (τ : Θ ⟶ Δ)
theorem identityLoop_square :
    comparisonSquare (StructuredIdentity.UaComparison.identityLoopReindex a σ) =
      comparisonSquare (reverseRestrict (uaIdentity a) σ) := by
  apply Term.ext
  intro x
  rfl
theorem identityLoop_as_reverseRestrict :
    StructuredIdentity.UaComparison.identityLoopReindex a σ = reverseRestrict (uaIdentity a) σ := rfl
theorem identityLoop_comp :
    reindexComparison (StructuredIdentity.UaComparison.identityLoopReindex a σ) τ =
      StructuredIdentity.UaComparison.identityLoopReindex a (τ ≫ σ) := by
  rw [identityLoop_as_reverseRestrict, identityLoop_as_reverseRestrict]
  exact reverseRestrict_comp (uaIdentity a) σ τ
theorem identityUa_reindex :
    reindexPath (StructureIdentity.Native.SIP.identityUa a) σ =
      StructureIdentity.Native.SIP.identityUa (σ ≫ a) := by
  unfold StructureIdentity.Native.SIP.identityUa
  rw [ua_reindex, HomotopyEquivalence.ofIso_reindex]
  rfl
noncomputable def restrictedIdentity :
    Term (homogeneousPath (paths (σ ≫ a) (σ ≫ a))
      (StructureIdentity.Native.SIP.identityUa (σ ≫ a))
      (homogeneousRefl (term (σ ≫ a)))) :=
  relabelComparison (reindexComparison (uaIdentity a) σ) (identityUa_reindex a σ) rfl
-- The unresolved witness has exactly this family, with both interval endpoints fixed.
noncomputable def identityCoherenceObligation : Family Δ :=
  homogeneousPath _ (restrictedIdentity a σ) (uaIdentity (σ ≫ a))
end SquareKit.Cubical.Presheaf.SeedProbe

end Seed
