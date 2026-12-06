import Examples.RestrictedGroupNerveNaturality.Original.FieldIdentity
import Examples.RestrictedGroupNerveNaturality.Original.FieldMapCharts
import Examples.RestrictedGroupNerveNaturality.Original.WholePreservation

section WholeMapsFromRecords
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryWholeMaps
open CategoryTheory EquivalenceFamilies RecoveryFieldsFamily
universe u
variable {Γ : Context.{u+1}} {A B C : Family Γ}
  (e d : Σ f : A ⟶ B, HomotopyEquivalence f) (g : B ⟶ C)
  (f₀ f₁ : A ⟶ C) (h₀ : e.1 ≫ g = f₀) (h₁ : d.1 ≫ g = f₁)
noncomputable def fromRecords
    (H : Term (homogeneousPath (equiv A B) (equivSections A B e) (equivSections A B d))) :=
  RecoveryIdentityFields.mapPathEndpoints _ _
    (RecoveryMapPath.conjugate (𝟙 A) g
      (homogeneousPathMap (PropositionExtension.first (isEquiv (universalMap A B))) H))
    f₀ f₁ ((Category.id_comp _).trans h₀) ((Category.id_comp _).trans h₁)
end SquareKit.Cubical.Presheaf.RecoveryWholeMaps

end WholeMapsFromRecords

section WholeMapEvaluation
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryWholeMaps
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ Θ : Context.{u+1}} {A B : Family Γ}
  (f g : A ⟶ B)
noncomputable def applyAtSub
    (H : Term (homogeneousPath (maps A B) (encodeMap f) (encodeMap g)))
    (τ : Θ ⟶ Γ) (x : Term (reindex A τ)) :
    Term (homogeneousPath (reindex B τ)
      (Term.map (Functor.whiskerLeft τ.mapElements f) x)
      (Term.map (Functor.whiskerLeft τ.mapElements g) x)) :=
  homogeneousReindex (RecoveryRightInput.appPath H) (pair τ x)
end SquareKit.Cubical.Presheaf.RecoveryWholeMaps

end WholeMapEvaluation
