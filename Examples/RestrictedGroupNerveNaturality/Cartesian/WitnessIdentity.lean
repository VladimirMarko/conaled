import Examples.RestrictedGroupNerveNaturality.Cartesian.WitnessChart
import Examples.RestrictedGroupNerveNaturality.Cartesian.RelationWitness
import Examples.RestrictedGroupNerveNaturality.Cartesian.WholeComparison
import Examples.RestrictedGroupNerveNaturality.Cartesian.SuppliedNaturality
import Examples.RestrictedGroupNerveNaturality.Cartesian.SeedSquare
import Examples.RestrictedGroupNerveNaturality.Cartesian.RightInverseComparison

/- WitnessAllValues -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
attribute [local irreducible] relationAtIso structuredMap explicitMap preservationToWhole
universe u
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s t : Term (liftedDecode a))
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
set_option linter.defProp false in
noncomputable def witness_all_values {x y : Γ.Elements} (h : x ⟶ y) (r : (interval Γ).obj y) :=
  (witness_before_relation a s t f E P h r).trans
    ((RecoveryRelationObservation.relation_witness_value a a s t (structured a f E s t P) h r).trans
      (heq_of_eq (supplied_structured_value a s t f E P h r)))
end SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
end

/- WitnessTermExt -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryWitnessCompletion
open CategoryTheory
universe u
variable {Γ : Context.{u}} (A : Family Γ) (a b : Term A)
theorem term_ext (p q : Term (homogeneousPath A a b))
    (e : ∀ {x y : Γ.Elements} (h : x ⟶ y) (r : (interval Γ).obj y),
      (p.val x).val.val h r = (q.val x).val.val h r) : p = q := by
  apply Term.ext
  intro x
  apply Subtype.ext
  apply PiElement.ext
  intro y h r
  exact e h r
end SquareKit.Cubical.Cartesian.RecoveryWitnessCompletion
end

/- WitnessIdentityLiteral -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
attribute [local irreducible] relationAtIso structuredMap explicitMap preservationToWhole
universe u
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s t : Term (liftedDecode a))
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
set_option linter.defProp false in
noncomputable def witness_observation_literal :=
  RecoveryWitnessCompletion.term_ext (liftedDecode a) (Term.map f s) t _ _
    (fun {x y} h r => eq_of_heq (witness_all_values a s t f E P (x := x) (y := y) h r))
end SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
end

/- InverseObservation -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryWitnessObservation
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ}
theorem inverse_of_observation (i : A ≅ B) (x : Term A) (y : Term B)
    (h : Term.map i.hom x = y) : x = Term.map i.inv y :=
  (Term.map_iso_roundtrip i x).symm.trans (congrArg (Term.map i.inv) h)
end SquareKit.Cubical.Cartesian.RecoveryWitnessObservation
end

/- ReorderedWitnessIdentity -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
attribute [local irreducible] relationAtIso structuredMap explicitMap preservationToWhole
universe u
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s t : Term (liftedDecode a))
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
theorem reordered_witness :
    reorderedWitness a s t f E P = Term.map (witnessIso a f E s t).inv P :=
  RecoveryWitnessObservation.inverse_of_observation (witnessIso a f E s t) _ P
    (witness_observation_literal a s t f E P)
end SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
end

/- GenericForwardCompleteInputs -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryPointedFields RecoveryActualWhole RecoveryActualPreservation RecoverySuppliedChart
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f) (s t : Term (liftedDecode a))
  (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
variable (hp : Term.map (newIndexCast a f E s t σ).hom (preservationInput a σ f E s t P) =
  Term.map (witnessIso (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (Term.reindex s σ) (Term.reindex t σ)).inv
    (homogeneousReindex P σ))
noncomputable def genericComplete := genericNaturality a σ f E s t P
  (RecoverySeedAssembled.mappedSeedComplete a s σ) hp
  (reordered_witness a s t f E P)
  (reordered_witness (σ ≫ a) (Term.reindex s σ) (Term.reindex t σ)
    (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (homogeneousReindex P σ))
end SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
end

/- GenericForwardRetag -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryPointedFields RecoveryActualWhole RecoveryActualPreservation RecoverySuppliedChart
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f) (s t : Term (liftedDecode a))
  (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
variable {x y : Term (objects .carrier Δ)}
  (p q : Term (homogeneousPath (objects .carrier Δ) x y))
  (ep : pathApp p = pathApp (reindexPath a a s t σ (genericPath a f E s t P)))
  (eq : pathApp q = pathApp (genericPath (σ ≫ a) (Functor.whiskerLeft σ.mapElements f)
    (E.reindex σ) (Term.reindex s σ) (Term.reindex t σ) (homogeneousReindex P σ)))
variable (hp : Term.map (newIndexCast a f E s t σ).hom (preservationInput a σ f E s t P) =
  Term.map (witnessIso (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (Term.reindex s σ) (Term.reindex t σ)).inv
    (homogeneousReindex P σ))
noncomputable def genericRetagged := RecoveryHigherBodies.comparison p q
  (reindexPath a a s t σ (genericPath a f E s t P))
  (genericPath (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ)
    (Term.reindex s σ) (Term.reindex t σ) (homogeneousReindex P σ))
  (genericComplete a σ f E s t P hp) ep eq
end SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
end
