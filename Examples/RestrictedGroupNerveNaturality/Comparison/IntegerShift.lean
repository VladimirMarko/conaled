import Examples.RestrictedGroupNerveRecovery
import Examples.RestrictedGroupNerveNaturality.Comparison.Substitution

/-! Nonidentity integer-shift specialization with the complete negation witness. -/

section
set_option autoImplicit false
set_option warningAsError true
namespace Examples.RestrictedGroupNerveComparison.SubstitutionControl
open CategoryTheory SquareKit.Cubical
def parameter : Presheaf.Context.{0} := (Functor.const Cubeᵒᵖ).obj Int
def shift : parameter ⟶ parameter where
  app _ := TypeCat.ofHom (fun n => n + 1)
  naturality _ _ _ := rfl
theorem shift_observation (I : Cubeᵒᵖ) (n : Int) : shift.app I n = n + 1 := rfl
theorem shift_nonidentity : shift ≠ 𝟙 parameter := by
  intro h
  have k := congrArg (fun f : parameter ⟶ parameter => f.app (Opposite.op ⟨0⟩) (0 : Int)) h
  change (1 : Int) = 0 at k
  omega
noncomputable def rebuiltSourceWitness
    (E : Presheaf.HomotopyEquivalence
      (sourceAut IntegerLoops.G parameter IntegerLoops.negation).hom) :=
  RebuiltRepresentation.sourceWitness IntegerLoops.G shift IntegerLoops.negation E
noncomputable def rebuiltTargetWitness
    (E : Cartesian.HomotopyEquivalence
      (targetAut IntegerLoops.G parameter IntegerLoops.negation).hom) :=
  RebuiltRepresentation.targetWitness IntegerLoops.G shift IntegerLoops.negation E
theorem sourceLoop : type_of% (RebuiltRepresentation.sourcePreservation
    IntegerLoops.G shift IntegerLoops.negation (Multiplicative.ofAdd (1 : Int))) :=
  RebuiltRepresentation.sourcePreservation IntegerLoops.G shift IntegerLoops.negation
    (Multiplicative.ofAdd (1 : Int))
theorem targetLoop : type_of% (RebuiltRepresentation.targetPreservation
    IntegerLoops.G shift IntegerLoops.negation (Multiplicative.ofAdd (1 : Int))) :=
  RebuiltRepresentation.targetPreservation IntegerLoops.G shift IntegerLoops.negation
    (Multiplicative.ofAdd (1 : Int))
end Examples.RestrictedGroupNerveComparison.SubstitutionControl
end

section
set_option autoImplicit false
set_option warningAsError true
namespace Examples.RestrictedGroupNerveComparison.SelectedPsiSubstitution
open CategoryTheory SquareKit.Cubical
open SubstitutionControl
noncomputable def integerShiftComplete
    (E : Presheaf.HomotopyEquivalence (sourceAut IntegerLoops.G parameter IntegerLoops.negation).hom) :=
  comparisonComplete IntegerLoops.G shift IntegerLoops.negation E (Multiplicative.ofAdd (1 : Int))
noncomputable def canonicalIntegerShift := integerShiftComplete
  (Presheaf.HomotopyEquivalence.ofIso (sourceAut IntegerLoops.G parameter IntegerLoops.negation))
end Examples.RestrictedGroupNerveComparison.SelectedPsiSubstitution
end
