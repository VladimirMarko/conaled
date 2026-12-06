import Examples.RestrictedGroupNerveNaturality.Comparison.RightRecovery
import Examples.RestrictedGroupNerveNaturality.Comparison.LeftRecovery

/-! Whole recovery consumers and the selected comparison boundary. -/

section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace Examples.RestrictedGroupNerveComparison.WholeRecoveryAssembly
open CategoryTheory SquareKit.Cubical StructuredRecoveryAlignment
variable (G : Type) [Group G] (Γ : Presheaf.Context.{0})
theorem psi_map : StructuredPathComparison.comparison G Γ =
    Cartesian.restrictFamilyMap (sourceInverse G Γ) ≫ recordToPath G Γ := rfl
variable (e : G ≃* G) (E : Presheaf.HomotopyEquivalence (sourceAut G Γ e).hom) (g : G)
noncomputable def selectedWholeRight := wholeRight G Γ (Pointed.sourceStructuredPath G Γ e E g)
noncomputable def selectedWholeLeft := leftPasting G Γ (Pointed.sourceStructured G Γ e E g)
theorem selectedLeft_bottom : type_of% (leftPasting_bottom G Γ (Pointed.sourceStructured G Γ e E g)) :=
  leftPasting_bottom G Γ (Pointed.sourceStructured G Γ e E g)
theorem selectedPsiBoundary : type_of% (rightMateBoundary G Γ (Pointed.sourceStructuredPath G Γ e E g)) :=
  rightMateBoundary G Γ (Pointed.sourceStructuredPath G Γ e E g)
noncomputable def integerRight (Γ : Presheaf.Context.{0})
    (E : Presheaf.HomotopyEquivalence (sourceAut IntegerLoops.G Γ IntegerLoops.negation).hom) :=
  selectedWholeRight IntegerLoops.G Γ IntegerLoops.negation E (Multiplicative.ofAdd (1 : Int))
noncomputable def integerLeft (Γ : Presheaf.Context.{0})
    (E : Presheaf.HomotopyEquivalence (sourceAut IntegerLoops.G Γ IntegerLoops.negation).hom) :=
  selectedWholeLeft IntegerLoops.G Γ IntegerLoops.negation E (Multiplicative.ofAdd (1 : Int))
end Examples.RestrictedGroupNerveComparison.WholeRecoveryAssembly
end
