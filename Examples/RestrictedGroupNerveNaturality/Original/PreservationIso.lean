import SquareKit.Internal.Cubical.StructureMapNaturality.Substitution

section IsoBoundary
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryActualPreservationIso
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
noncomputable def fromPointIso {Γ : Context.{u}} {A : Family Γ}
    (c : HomotopyContractible A) (a : Term A) (T : Family (total A))
    (R Q : Family (total T)) (I : Family (total (reindex T (pair (𝟙 Γ) a))))
    (i : reindex R (liftSub T (pair (𝟙 Γ) a)) ≅ I)
    (e : Σ f : I ⟶ reindex Q (liftSub T (pair (𝟙 Γ) a)), HomotopyEquivalence f)
    (FA : Filling A) (hFA : FA.Lawful) (FT : Filling T) (hFT : FT.Lawful)
    (FR : Filling R) (hFR : FR.Lawful) (FQ : Filling Q) (hFQ : FQ.Lawful) :
    Σ g : R ⟶ Q, HomotopyEquivalence g :=
  equivalenceFromPoint c a T R Q (i.hom ≫ e.1) (e.2.conjugateIso i (Iso.refl _))
    FA hFA FT hFT FR hFR FQ hFQ
 theorem map_iso {Γ : Context.{u}} {A : Family Γ}
    (c : HomotopyContractible A) (a : Term A) (T : Family (total A))
    (R Q : Family (total T)) (I : Family (total (reindex T (pair (𝟙 Γ) a))))
    (i : reindex R (liftSub T (pair (𝟙 Γ) a)) ≅ I)
    (e : Σ f : I ⟶ reindex Q (liftSub T (pair (𝟙 Γ) a)), HomotopyEquivalence f)
    (FA : Filling A) (hFA : FA.Lawful) (FT : Filling T) (hFT : FT.Lawful)
    (FR : Filling R) (hFR : FR.Lawful) (FQ : Filling Q) (hFQ : FQ.Lawful) :
    (fromPointIso c a T R Q I i e FA hFA FT hFT FR hFR FQ hFQ).1 =
      RecoveryMapExtensionSubstitution.mapOf c a T R Q (i.hom ≫ e.1) FA hFA FT hFT FR hFR FQ :=
  RecoveryMapExtensionSubstitution.actual_map c a T R Q (i.hom ≫ e.1)
    (e.2.conjugateIso i (Iso.refl _)) FA hFA FT hFT FR hFR FQ hFQ
end SquareKit.Cubical.Presheaf.RecoveryActualPreservationIso

end IsoBoundary
