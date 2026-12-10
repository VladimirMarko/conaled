import SquareKit.Internal.Cubical.StructureMapNaturality.Substitution

section EquivalencePathEvaluation
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryEquivalencePathEvaluation
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ : Context.{u}} {A B : Family Γ}
  (e d : Σ f : A ⟶ B, HomotopyEquivalence f)
noncomputable def applyAt
    (H : Term (homogeneousPath (equiv A B) (equivSections A B e) (equivSections A B d)))
    (x : Term A) : Term (homogeneousPath B (Term.map e.1 x) (Term.map d.1 x)) :=
  homogeneousReindex
    (RecoveryRightInput.appPath (homogeneousPathMap (PropositionExtension.first (isEquiv (universalMap A B))) H))
    (pair (𝟙 Γ) x)
end SquareKit.Cubical.Presheaf.RecoveryEquivalencePathEvaluation

end EquivalencePathEvaluation
