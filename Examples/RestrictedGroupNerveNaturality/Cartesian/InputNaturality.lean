import Examples.RestrictedGroupNerveNaturality.Cartesian.InputObservation
import Examples.RestrictedGroupNerveNaturality.Cartesian.WholeComparison
import Examples.RestrictedGroupNerveNaturality.Cartesian.WitnessIdentity
import Examples.RestrictedGroupNerveNaturality.Cartesian.RightInverseComparison
import Examples.RestrictedGroupNerveNaturality.Cartesian.SeedSquare
import Examples.RestrictedGroupNerveNaturality.Cartesian.SuppliedNaturality

/- ExactAdapterApplied -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryExplicitInput
open CategoryTheory EquivalenceFamilies SmallUniverse
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u})
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (s t : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
  (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
set_option linter.defProp false in
noncomputable def exactAdapterApplied := compositeFunctorAdapter a f E s t σ P (fun x => normalizedFunctorBody a f E s t σ P x)
end SquareKit.Cubical.Cartesian.RecoveryExplicitInput
end

/- PathReindexBeta -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryExplicitInput
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ Δ : Context.{u}} {A : Family Γ} {a b : Term A}
theorem reindex_iso_beta (p : Term (homogeneousPath A a b)) (σ : Δ ⟶ Γ) :
    Term.map (homogeneousReindexIso A a b σ).hom (Term.reindex p σ) = homogeneousReindex p σ := rfl
end SquareKit.Cubical.Cartesian.RecoveryExplicitInput
end

/- InverseObserved -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryExplicitInput
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ}
theorem inverse_observed (i : A ≅ B) (x : Term A) (y : Term B)
    (h : Term.map i.hom x = y) : x = Term.map i.inv y :=
  (Term.map_iso_roundtrip i x).symm.trans (congrArg (Term.map i.inv) h)
end SquareKit.Cubical.Cartesian.RecoveryExplicitInput
end

/- InputInverseLiteral -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryExplicitInput
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP
open RecoverySuppliedWhole RecoveryPointedFields RecoverySuppliedChart
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u})
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (s t : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
  (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
set_option linter.defProp false in
noncomputable def inputObservedLiteral :=
  (exactAdapterApplied a f E s t σ P).trans (reindex_iso_beta P σ)
set_option linter.defProp false in
noncomputable def inputInverseLiteral := inverse_observed
  (witnessIso (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (Term.reindex s σ) (Term.reindex t σ)) _ _
  (inputObservedLiteral a f E s t σ P)
end SquareKit.Cubical.Cartesian.RecoveryExplicitInput
end

/- MapFamilyObservation -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryExplicitInput
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B C D : Family Γ}
theorem map_family_heq (hA : A = C) (hB : B = D)
    (f : A ⟶ B) (g : C ⟶ D) (hf : HEq f g)
    (p : Term A) (q : Term C) (hp : HEq p q) : HEq (Term.map f p) (Term.map g q) := by
  cases hA
  cases hB
  cases eq_of_heq hf
  cases eq_of_heq hp
  rfl
end SquareKit.Cubical.Cartesian.RecoveryExplicitInput
end

/- InputMapPresentation -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryExplicitInput
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP
open RecoverySuppliedWhole RecoveryPointedFields RecoverySuppliedChart
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u})
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (s t : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
  (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
set_option linter.defProp false in
noncomputable def inputMapPresentation := map_family_heq
  (A := Functor.comp (oldIndex a f E t σ).mapElements (reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ)) (newFields a σ)))
  (B := reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ))
    (dataIndex (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (Term.reindex t σ)))
  (C := reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ)) (oldIndex a f E t σ ≫ newFields a σ))
  (D := reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ))
    (dataIndex (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (Term.reindex t σ)))
  rfl rfl
  (@Iso.hom (Functor Δ.Elements (Type (u+1))) _
    (Functor.comp (oldIndex a f E t σ).mapElements (reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ)) (newFields a σ)))
    (reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ))
      (dataIndex (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (Term.reindex t σ)))
    (newIndexCast a f E s t σ))
  (newIndexCast a f E s t σ).hom HEq.rfl
  (preservationInput a σ f E s t P) (preservationInput a σ f E s t P) HEq.rfl
end SquareKit.Cubical.Cartesian.RecoveryExplicitInput
end

/- PreservationInputNaturality -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryExplicitInput
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP
open RecoverySuppliedWhole RecoveryPointedFields RecoverySuppliedChart
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u})
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (s t : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
  (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
theorem preservation_input :
    Term.map (newIndexCast a f E s t σ).hom (preservationInput a σ f E s t P) =
      Term.map (witnessIso (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (Term.reindex s σ) (Term.reindex t σ)).inv
        (homogeneousReindex P σ) :=
  (eq_of_heq (inputMapPresentation a f E s t σ P)).symm.trans (inputInverseLiteral a f E s t σ P)
end SquareKit.Cubical.Cartesian.RecoveryExplicitInput
end

/- GenericForwardUnconditional -/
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
noncomputable def genericForward := genericRetagged a σ f E s t P p q ep eq
  (RecoveryExplicitInput.preservation_input a f E s t σ P)
end SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
end
