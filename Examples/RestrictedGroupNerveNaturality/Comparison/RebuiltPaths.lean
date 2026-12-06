import Examples.RestrictedGroupNerveRecovery

/-! Higher paths for the rebuilt target structure. -/

section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryRebuiltHigher
open CategoryTheory
universe u
variable {Γ Δ : Context.{u+1}} {A : Family Γ} {B : Family Δ}
  (a b : Term A) (σ : Δ ⟶ Γ) (f : reindex A σ ⟶ B)
  (c d : Term B) (hc : Term.map f (Term.reindex a σ) = c) (hd : Term.map f (Term.reindex b σ) = d)
def familyMap : reindex (homogeneousPath A a b) σ ⟶ homogeneousPath B c d :=
  (EquivalenceFamilies.homogeneousReindexIso A a b σ).hom ≫
    HomotopyLevels.pathMap f (Term.reindex a σ) (Term.reindex b σ) ≫
    (PathMapCoherence.endpointIso hc hd).hom
def path (p : Term (homogeneousPath A a b)) :=
  Term.map (PathMapCoherence.endpointIso hc hd).hom
    (homogeneousPathMap f (homogeneousReindex p σ))
theorem familyMap_path (p : Term (homogeneousPath A a b)) :
    Term.map (familyMap a b σ f c d hc hd) (Term.reindex p σ) = path a b σ f c d hc hd p := by
  exact congrArg (Term.map (PathMapCoherence.endpointIso hc hd).hom)
    (StructureIdentity.Coherence.Coded.pathMap_eq f (homogeneousReindex p σ))
noncomputable def higher {p q : Term (homogeneousPath A a b)}
    (H : Term (homogeneousPath (homogeneousPath A a b) p q)) :
    Term (homogeneousPath (homogeneousPath B c d)
      (path a b σ f c d hc hd p) (path a b σ f c d hc hd q)) :=
  Term.map (PathMapCoherence.endpointIso (familyMap_path a b σ f c d hc hd p)
    (familyMap_path a b σ f c d hc hd q)).hom
      (homogeneousPathMap (familyMap a b σ f c d hc hd) (homogeneousReindex H σ))
end SquareKit.Cubical.Cartesian.RecoveryRebuiltHigher
end

section
set_option autoImplicit false
set_option warningAsError true
namespace Examples.RestrictedGroupNerveComparison.RebuiltPointSubstitution
open CategoryTheory SquareKit.Cubical
variable (G : Type) [Group G] {Γ Δ : Presheaf.Context.{0}} (σ : Δ ⟶ Γ)
variable {p q : Cartesian.Term (Cartesian.homogeneousPath
  (Cartesian.StructureIdentity.Native.objects .carrier (Cartesian.raisedContext (Cartesian.restrict Γ)))
  (Cartesian.StructureIdentity.Native.objectOf .carrier (targetCode G Γ) (Pointed.targetPoint G Γ))
  (Cartesian.StructureIdentity.Native.objectOf .carrier (targetCode G Γ) (Pointed.targetPoint G Γ)))}
noncomputable def targetHigher (H : Cartesian.Term (Cartesian.homogeneousPath _ p q)) :=
  Cartesian.RecoveryRebuiltHigher.higher
    (Cartesian.StructureIdentity.Native.objectOf .carrier (targetCode G Γ) (Pointed.targetPoint G Γ))
    (Cartesian.StructureIdentity.Native.objectOf .carrier (targetCode G Γ) (Pointed.targetPoint G Γ))
    (Cartesian.raisedSub (Functor.whiskerLeft Cartesian.inclusion.op σ))
    (Cartesian.StructureIdentity.Native.objectsReindexIso .carrier
      (Cartesian.raisedSub (Functor.whiskerLeft Cartesian.inclusion.op σ))).hom
    (Cartesian.StructureIdentity.Native.objectOf .carrier (targetCode G Δ) (Pointed.targetPoint G Δ))
    (Cartesian.StructureIdentity.Native.objectOf .carrier (targetCode G Δ) (Pointed.targetPoint G Δ))
    (targetObject G σ) (targetObject G σ) H
end Examples.RestrictedGroupNerveComparison.RebuiltPointSubstitution
end
