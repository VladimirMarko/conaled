import Examples.RestrictedGroupNerveNaturality.Cartesian.SuppliedWholeChart

/- PathEndpointObservation -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryWitnessObservation
open CategoryTheory
universe u
variable {Γ : Context.{u}} (A : Family Γ) {a b c d : Term A}
theorem endpoint_cast_value (ha : a = c) (hb : b = d)
    (e : homogeneousPath A a b = homogeneousPath A c d) {x y : Γ.Elements}
    (q : (homogeneousPath A a b).obj x) (h : x ⟶ y) (r : (interval Γ).obj y) :
    (((eqToIso e).hom.app x q).val.val h r) = q.val.val h r := by
  cases ha
  cases hb
  rfl
end SquareKit.Cubical.Cartesian.RecoveryWitnessObservation
end

/- WitnessChartObservation -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP
universe u
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s t : Term (liftedDecode a))
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
theorem witness_chart_value
    (w : Term (reindex (preservationWitnesses .carrier a s) (dataIndex a f E t)))
    {x y : Γ.Elements} (h : x ⟶ y) (r : (interval Γ).obj y) :
    (((Term.map (witnessIso a f E s t).hom w).val x).val.val h r) =
      (w.val x).val.val ((dataIndex a f E t).mapElements.map h) r := by
  exact RecoveryWitnessObservation.endpoint_cast_value _
    (congrArg₂ (fun k q => Term.map k q) (map_at a f E t) (source_at a f E s t))
    (target_at a f E t) _ _ h r
end SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
end

/- PathIndexObservation -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryWitnessObservation
open CategoryTheory
universe u
variable {Γ Δ : Context.{u}} (B : Family Γ) (s t : Term B)
theorem index_cast_value (σ τ : Δ ⟶ Γ) (e : σ = τ)
    (p : Term (reindex (homogeneousPath B s t) σ))
    {x y : Δ.Elements} (h : x ⟶ y) (r : (interval Δ).obj y) :
    HEq (((Term.map (eqToIso (congrArg (reindex (homogeneousPath B s t)) e)).hom p).val x).val.val
      (τ.mapElements.map h) r)
      ((p.val x).val.val (σ.mapElements.map h) r) := by
  cases e
  rfl
end SquareKit.Cubical.Cartesian.RecoveryWitnessObservation
end

/- FamilyIndexObservation -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryWitnessObservation
open CategoryTheory
universe u v
variable {Γ Δ : Context.{u}} (A : Family Γ)
theorem family_index_cast (σ τ : Δ ⟶ Γ) (e : σ = τ)
    (p : Term (reindex A σ)) (T : (Δ ⟶ Γ) → Sort v)
    (O : ∀ ρ, Term (reindex A ρ) → T ρ) :
    HEq (O τ (Term.map (eqToIso (congrArg (reindex A) e)).hom p)) (O σ p) := by
  cases e
  rfl
end SquareKit.Cubical.Cartesian.RecoveryWitnessObservation
end

/- ReorderedFamilyIndex -/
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
noncomputable def reordered_family_index {x y : Γ.Elements} (h : x ⟶ y) (r : (interval Γ).obj y) :=
  RecoveryWitnessObservation.family_index_cast (preservationWitnesses .carrier a s)
    (relationIndex a f E s t P ≫ Reordered.dataIndex .carrier a s) (dataIndex a f E t)
    (data_index a s t f E P)
    (Term.reindex (Reordered.witness .carrier a s) (relationIndex a f E s t P))
    (fun ρ => (liftedDecode (targetCode .carrier a)).obj (ρ.mapElements.obj y))
    (fun ρ p => (p.val x).val.val (ρ.mapElements.map h) r)
end SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
end

/- WitnessChartExpanded -/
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
noncomputable def witness_chart_expanded {x y : Γ.Elements} (h : x ⟶ y) (r : (interval Γ).obj y) :=
  (heq_of_eq (witness_chart_value a s t f E (Term.map (eqToIso (congrArg (reindex (preservationWitnesses .carrier a s))
      (data_index a s t f E P))).hom
      (Term.reindex (Reordered.witness .carrier a s) (relationIndex a f E s t P))) h r))
end SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
end

/- WitnessBeforeRelation -/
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
noncomputable def witness_before_relation {x y : Γ.Elements} (h : x ⟶ y) (r : (interval Γ).obj y) :=
  (witness_chart_expanded a s t f E P h r).trans
    (reordered_family_index a s t f E P h r)
end SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
end

/- SuppliedStructuredObservation -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP
attribute [local irreducible] suppliedEquivalenceFiberIso
universe u
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s t : Term (liftedDecode a))
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
theorem supplied_structured_value {x y : Γ.Elements} (h : x ⟶ y) (r : (interval Γ).obj y) :
    ((structured a f E s t P).val x).2.val.val
      (extendHom (equiv (liftedDecode a) (liftedDecode a)) h ((structured a f E s t P).val x).1) r =
      (P.val x).val.val h r :=
  Examples.RestrictedGroupNerveComparison.Pointed.Correction.FullPointed.endpoint_eval s t f E P h r
end SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
end
