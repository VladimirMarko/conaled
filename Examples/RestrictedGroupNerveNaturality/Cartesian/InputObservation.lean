import Examples.RestrictedGroupNerveNaturality.Cartesian.SeedCharts
import Examples.RestrictedGroupNerveNaturality.Cartesian.SuppliedNaturality
import Examples.RestrictedGroupNerveNaturality.Cartesian.SeedSquare

/- ExplicitChartObservation -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoverySuppliedChartExplicit
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ : Context.{u}} {R C : Family Γ} {s t s' t' : Term C}
theorem chart_hom_body_explicit (i : R ≅ homogeneousPath C s t) (hs : s = s') (ht : t = t')
    (c : R ≅ homogeneousPath C s' t')
    (hc : c = i ≪≫ eqToIso (congrArg₂ (homogeneousPath C) hs ht))
    (x : Γ.Elements) (p : R.obj x) :
    (((@Iso.hom (Functor Γ.Elements (Type u)) _ R (homogeneousPath C s' t') c).app x p).val) =
      (i.hom.app x p).val :=
  RecoverySuppliedChart.chart_hom_body i hs ht c hc x p
end SquareKit.Cubical.Cartesian.RecoverySuppliedChartExplicit
end

/- ExplicitWitnessObservation -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySuppliedChartExplicit
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
open RecoverySourceSeed RecoverySuppliedWhole RecoverySuppliedChart
universe u
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u})
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (s t : Term (liftedDecode a))
set_option linter.defProp false in
noncomputable def witnessHomObservation := chart_hom_body_explicit (R := reindex (preservationWitnesses .carrier a s) (dataIndex a f E t)) (C := liftedDecode a) (s' := Term.map f s) (t' := t)
  (rawAlong a s (dataIndex a f E t))
  (congrArg₂ (fun k q => Term.map k q) (map_at a f E t) (source_at a f E s t))
  (target_at a f E t) (witnessIso a f E s t) rfl
set_option linter.defProp false in
noncomputable def witnessInvObservation := chart_inv_body (R := reindex (preservationWitnesses .carrier a s) (dataIndex a f E t)) (C := liftedDecode a) (s' := Term.map f s) (t' := t)
  (rawAlong a s (dataIndex a f E t))
  (congrArg₂ (fun k q => Term.map k q) (map_at a f E t) (source_at a f E s t))
  (target_at a f E t) (witnessIso a f E s t) rfl
end SquareKit.Cubical.Cartesian.RecoverySuppliedChartExplicit
end

/- ExplicitWitnessCast -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySuppliedChartExplicit
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
open RecoverySourceSeed RecoverySuppliedWhole RecoverySuppliedChart
universe u
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u})
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (s t : Term (liftedDecode a))
set_option linter.defProp false in
noncomputable def witnessRawThroughCast
    (ρ : Γ ⟶ total (targetData .carrier a)) (e : ρ = dataIndex a f E t)
    (c : reindex (preservationWitnesses .carrier a s) ρ ≅
      reindex (preservationWitnesses .carrier a s) (dataIndex a f E t))
    (hc : c = eqToIso (congrArg (reindex (preservationWitnesses .carrier a s)) e))
    (x : Γ.Elements) (p : (reindex (preservationWitnesses .carrier a s) ρ).obj x) :=
  (heq_of_eq (witnessHomObservation a f E s t x (c.hom.app x p))).trans
    (reindex_cast_actual
      (reindex (targetCarrier a) (projection (targetData .carrier a)))
      (Term.map (Functor.whiskerLeft (projection (targetData .carrier a)).mapElements
        (carrierEquivalence a).1) (sourceStructure .carrier a s))
      (targetStructure .carrier a) ρ (dataIndex a f E t) e c hc x p)
end SquareKit.Cubical.Cartesian.RecoverySuppliedChartExplicit
end

/- ExplicitInputObservation -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryExplicitInput
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
open RecoverySourceSeed RecoverySuppliedWhole RecoveryPointedFields RecoverySuppliedChart
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u})
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (s t : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
variable (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
set_option linter.defProp false in
noncomputable def newWitnessObservation (x : Δ.Elements) :=
  RecoverySuppliedChartExplicit.witnessHomObservation (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ)
    (Term.reindex s σ) (Term.reindex t σ) x
    ((newIndexCast a f E s t σ).hom.app x ((preservationInput a σ f E s t P).val x))
set_option linter.defProp false in
noncomputable def newCastWitnessObservation (x : Δ.Elements) :=
  RecoverySuppliedChartExplicit.witnessRawThroughCast (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ)
    (Term.reindex s σ) (Term.reindex t σ)
    (oldIndex a f E t σ ≫ newFields a σ) (new_index a f E t σ)
    (newIndexCast a f E s t σ) rfl x ((preservationInput a σ f E s t P).val x)
set_option linter.defProp false in
noncomputable def newBodyObservation (x : Δ.Elements) :=
  (newCastWitnessObservation a f E s t σ P x).trans (heq_of_eq
    ((composeContextual a f E s t σ x ((oldWitness a f E s t P).val (σ.mapElements.obj x))).trans
      ((chartContextual a f E s t σ x ((oldWitness a f E s t P).val (σ.mapElements.obj x))).trans
        (oldComposeContextual a f E s t σ x ((oldWitness a f E s t P).val (σ.mapElements.obj x))).symm)))
set_option linter.defProp false in
noncomputable def wholeBodyObservation (x : Δ.Elements) :=
  (newBodyObservation a f E s t σ P x).trans (heq_of_eq (oldBodyObservation a f E s t σ P x))
end SquareKit.Cubical.Cartesian.RecoveryExplicitInput
end

/- PathBodyExt -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryCanonicalInput
open CategoryTheory
universe u
variable {Γ : Context.{u}} {C : Family Γ} {s t : Term C}
theorem term_path_eq (p q : Term (homogeneousPath C s t))
    (H : ∀ x, HEq ((p.val x).val) ((q.val x).val)) : p = q := by
  apply Term.ext
  intro x
  exact Subtype.ext (eq_of_heq (H x))
end SquareKit.Cubical.Cartesian.RecoveryCanonicalInput
end

/- CompositeBodyExt -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryCanonicalInput
open CategoryTheory
universe u
variable {Γ : Context.{u}} {R S C : Family Γ} {a b : Term C}
theorem composite_path_eq (f : R ⟶ S) (g : S ⟶ homogeneousPath C a b)
    (p : Term R) (q : Term (homogeneousPath C a b))
    (H : ∀ x, HEq ((g.app x (f.app x (p.val x))).val) ((q.val x).val)) :
    Term.map g (Term.map f p) = q :=
  term_path_eq _ _ H
end SquareKit.Cubical.Cartesian.RecoveryCanonicalInput
end

/- CompositeMapsExt -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryCanonicalInput
open CategoryTheory
universe u
variable {Γ : Context.{u}} {R S T C : Family Γ} {a b : Term C}
theorem composite_maps_path_eq (f : R ⟶ S) (g : S ⟶ homogeneousPath C a b)
    (k : T ⟶ homogeneousPath C a b) (p : Term R) (q : Term T)
    (H : ∀ x, HEq ((g.app x (f.app x (p.val x))).val) ((k.app x (q.val x)).val)) :
    Term.map g (Term.map f p) = Term.map k q :=
  term_path_eq _ _ H
end SquareKit.Cubical.Cartesian.RecoveryCanonicalInput
end

/- CompositeFunctorAdapter -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryExplicitInput
open RecoveryCanonicalInput
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP
open RecoverySuppliedWhole RecoveryPointedFields RecoverySuppliedChart
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u})
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (s t : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
  (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
set_option linter.defProp false in
noncomputable def compositeFunctorAdapter := composite_maps_path_eq
  (R := Functor.comp (oldIndex a f E t σ).mapElements (reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ)) (newFields a σ)))
  (@Iso.hom (Functor Δ.Elements (Type (u+1))) _
    (Functor.comp (oldIndex a f E t σ).mapElements (reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ)) (newFields a σ)))
    (reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ))
      (dataIndex (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (Term.reindex t σ)))
    (newIndexCast a f E s t σ))
  (witnessIso (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (Term.reindex s σ) (Term.reindex t σ)).hom
  (homogeneousReindexIso (liftedDecode a) (Term.map f s) t σ).hom
  (preservationInput a σ f E s t P) (Term.reindex P σ)
end SquareKit.Cubical.Cartesian.RecoveryExplicitInput
end

/- InputCastFunctorApplication -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryExplicitInput
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP
open RecoverySuppliedWhole RecoveryPointedFields RecoverySuppliedChart RecoverySourceSeed
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u})
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (s t : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
  (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
set_option linter.defProp false in
noncomputable def inputCastFunctorApplication (x : Δ.Elements) := context_application
  (Γ := Δ) (Δ := Δ)
  (A := reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ)) (oldIndex a f E t σ ≫ newFields a σ))
  (B := reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ))
    (dataIndex (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (Term.reindex t σ)))
  (C := Functor.comp (oldIndex a f E t σ).mapElements (reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ)) (newFields a σ)))
  (D := reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ))
    (dataIndex (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (Term.reindex t σ)))
  rfl HEq.rfl HEq.rfl
  (@Iso.hom (Functor Δ.Elements (Type (u+1))) _
    (reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ)) (oldIndex a f E t σ ≫ newFields a σ))
    (reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ))
      (dataIndex (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (Term.reindex t σ)))
    (newIndexCast a f E s t σ))
  (@Iso.hom (Functor Δ.Elements (Type (u+1))) _
    (Functor.comp (oldIndex a f E t σ).mapElements (reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ)) (newFields a σ)))
    (reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ))
      (dataIndex (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (Term.reindex t σ)))
    (newIndexCast a f E s t σ)) HEq.rfl x x HEq.rfl
  ((preservationInput a σ f E s t P).val x) ((preservationInput a σ f E s t P).val x) HEq.rfl
end SquareKit.Cubical.Cartesian.RecoveryExplicitInput
end

/- InputCastFunctorBody -/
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
noncomputable def inputCastFunctorBody (x : Δ.Elements) := heq_of_eq (congrArg
  (fun z => (((@Iso.hom (Functor Δ.Elements (Type (u+1))) _
    (reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ))
      (dataIndex (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (Term.reindex t σ)))
    (homogeneousPath (liftedDecode (σ ≫ a))
      (Term.map (A := liftedDecode (σ ≫ a)) (B := liftedDecode (σ ≫ a)) (Functor.whiskerLeft σ.mapElements f) (Term.reindex s σ)) (Term.reindex t σ))
    (witnessIso (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ)
      (Term.reindex s σ) (Term.reindex t σ))).app x z).val)) (eq_of_heq (inputCastFunctorApplication a f E s t σ P x)))
set_option linter.defProp false in
noncomputable def normalizedFunctorBody (x : Δ.Elements) :=
  (inputCastFunctorBody a f E s t σ P x).symm.trans (wholeBodyObservation a f E s t σ P x)
end SquareKit.Cubical.Cartesian.RecoveryExplicitInput
end
