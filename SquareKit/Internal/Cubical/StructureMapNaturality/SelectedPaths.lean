import SquareKit.Internal.Cubical.HomotopyLevelTransport
import SquareKit.Internal.Cubical.CartesianNativePathWhiskering
import SquareKit.Internal.Cubical.NativeStructureCoherence
import SquareKit.Internal.Cubical.CartesianNativeStructureCoherence
import SquareKit.Internal.Cubical.CartesianPathMapCoherence

set_option autoImplicit false
set_option warningAsError true

namespace Examples.RestrictedGroupNerveComparison.Pointed.GenericField
open CategoryTheory SquareKit.Cubical.Presheaf
open StructureIdentity.Native
universe u
variable {Ξ : Context.{u+1}} (a b : Ξ ⟶ smallFamilyCodes.{u})
variable (s : Term (SmallUniverse.liftedDecode a)) (t : Term (SmallUniverse.liftedDecode b))
noncomputable def carrierPath
    (p : Term (homogeneousPath (objects .carrier Ξ) (objectOf .carrier a s) (objectOf .carrier b t))) :
    Term (SmallUniverse.NativeUnivalence.paths a b) :=
  Term.map (HomotopyLevels.pathMap (SIP.Exchange.first (SIP.objectFields (.carrier : SquareKit.StructureIdentity.Description.{u})))
    (objectOf .carrier a s) (objectOf .carrier b t)) p
noncomputable def pointAlong
    (p : Term (homogeneousPath (objects .carrier Ξ) (objectOf .carrier a s) (objectOf .carrier b t))) :
    Term (SmallUniverse.liftedDecode (SmallUniverse.codeOfPath (carrierPath a b s t p))) :=
  sigmaSnd (Term.map (objectsReindexIso .carrier (projection (interval Ξ))).hom (pathApp p))

theorem carrier_record (q : Term (equivalences .carrier s t)) :
    carrierPath a b s t (Term.map (StructuredIdentity.UaComparison.explicitMap .carrier a s b t) q) =
    SmallUniverse.NativeUnivalence.ua a b
      ((EquivalenceFamilies.equivSections _ _).symm (sigmaFst q)).1
      ((EquivalenceFamilies.equivSections _ _).symm (sigmaFst q)).2 :=
  StructuredIdentity.UaComparison.explicitMap_carrier_ua .carrier a s b t q

section TransportPoint
variable (p : Term (homogeneousPath (objects .carrier Ξ) (objectOf .carrier a s) (objectOf .carrier b t)))
variable (q : Term (SmallUniverse.NativeUnivalence.paths a b)) (h : carrierPath a b s t p = q)
noncomputable def transportPoint : Term (SmallUniverse.liftedDecode (SmallUniverse.codeOfPath q)) :=
  Term.convert (congrArg (fun r => SmallUniverse.liftedDecode (SmallUniverse.codeOfPath r)) h) (pointAlong a b s t p)
theorem transportPoint_zero_heq (x : Ξ.Elements) :
    HEq ((transportPoint a b s t p q h).val ((endpointSub Ξ false).mapElements.obj x)) (s.val x) := by
  have hp := (Sigma.mk.inj (congrArg (fun z => z.val x) (pathApp_zero p))).2
  exact (Term.convert_val_heq (congrArg (fun r => SmallUniverse.liftedDecode (SmallUniverse.codeOfPath r)) h)
    (pointAlong a b s t p) ((endpointSub Ξ false).mapElements.obj x)).trans hp
theorem transportPoint_one_heq (x : Ξ.Elements) :
    HEq ((transportPoint a b s t p q h).val ((endpointSub Ξ true).mapElements.obj x)) (t.val x) := by
  have hp := (Sigma.mk.inj (congrArg (fun z => z.val x) (pathApp_one p))).2
  exact (Term.convert_val_heq (congrArg (fun r => SmallUniverse.liftedDecode (SmallUniverse.codeOfPath r)) h)
    (pointAlong a b s t p) ((endpointSub Ξ true).mapElements.obj x)).trans hp
theorem eqToHom_val_heq {A B : Family Ξ} (h : A = B) (x : Ξ.Elements) (z : A.obj x) :
    HEq ((eqToHom h).app x z) z := by
  cases h
  rfl
theorem transportPoint_zero :
    Term.map (eqToHom (SmallUniverse.NativeUnivalence.decode_zero q))
      (Term.reindex (transportPoint a b s t p q h) (endpointSub Ξ false)) = s := by
  apply Term.ext
  intro x
  exact eq_of_heq ((eqToHom_val_heq _ _ _).trans (transportPoint_zero_heq a b s t p q h x))
theorem transportPoint_one :
    Term.map (eqToHom (SmallUniverse.NativeUnivalence.decode_one q))
      (Term.reindex (transportPoint a b s t p q h) (endpointSub Ξ true)) = t := by
  apply Term.ext
  intro x
  exact eq_of_heq ((eqToHom_val_heq _ _ _).trans (transportPoint_one_heq a b s t p q h x))
end TransportPoint

section SuppliedPoint
variable (q : Term (equivalences .carrier s t))
variable (R : Σ f : SmallUniverse.liftedDecode a ⟶ SmallUniverse.liftedDecode b, HomotopyEquivalence f)
variable (hR : (EquivalenceFamilies.equivSections _ _).symm (sigmaFst q) = R)
noncomputable def suppliedPoint :=
  let h := (carrier_record a b s t q).trans
    (congrArg (fun R : Σ f : SmallUniverse.liftedDecode a ⟶ SmallUniverse.liftedDecode b, HomotopyEquivalence f =>
      SmallUniverse.NativeUnivalence.ua a b R.1 R.2) hR)
  transportPoint a b s t (Term.map (StructuredIdentity.UaComparison.explicitMap .carrier a s b t) q)
    (SmallUniverse.NativeUnivalence.ua a b R.1 R.2) h
theorem suppliedPoint_zero :
    Term.map (eqToHom (SmallUniverse.NativeUnivalence.decode_zero (SmallUniverse.NativeUnivalence.ua a b R.1 R.2)))
      (Term.reindex (suppliedPoint a b s t q R hR) (endpointSub Ξ false)) = s :=
by
  have hc := (carrier_record a b s t q).trans
    (congrArg (fun R : Σ f : SmallUniverse.liftedDecode a ⟶ SmallUniverse.liftedDecode b, HomotopyEquivalence f =>
      SmallUniverse.NativeUnivalence.ua a b R.1 R.2) hR)
  exact transportPoint_zero a b s t (Term.map (StructuredIdentity.UaComparison.explicitMap .carrier a s b t) q)
    (SmallUniverse.NativeUnivalence.ua a b R.1 R.2) hc
theorem suppliedPoint_one :
    Term.map (eqToHom (SmallUniverse.NativeUnivalence.decode_one (SmallUniverse.NativeUnivalence.ua a b R.1 R.2)))
      (Term.reindex (suppliedPoint a b s t q R hR) (endpointSub Ξ true)) = t :=
by
  have hc := (carrier_record a b s t q).trans
    (congrArg (fun R : Σ f : SmallUniverse.liftedDecode a ⟶ SmallUniverse.liftedDecode b, HomotopyEquivalence f =>
      SmallUniverse.NativeUnivalence.ua a b R.1 R.2) hR)
  exact transportPoint_one a b s t (Term.map (StructuredIdentity.UaComparison.explicitMap .carrier a s b t) q)
    (SmallUniverse.NativeUnivalence.ua a b R.1 R.2) hc
end SuppliedPoint

variable (f : SmallUniverse.liftedDecode a ⟶ SmallUniverse.liftedDecode b) (E : HomotopyEquivalence f)
variable (P : Term (preserves .carrier f E.selectedInverse s t))
noncomputable def structured := sigmaIntro (EquivalenceFamilies.equivSections _ _ ⟨f,E⟩)
  (Term.map (suppliedEquivalenceFiberIso .carrier f E s t).inv P)
noncomputable def structuredPath := Term.map
  (StructuredIdentity.UaComparison.explicitMap .carrier a s b t) (structured a b s t f E P)
theorem structured_record : (EquivalenceFamilies.equivSections _ _).symm
    (sigmaFst (structured a b s t f E P)) = ⟨f,E⟩ := by
  simp only [structured, sigmaFst_intro, Equiv.symm_apply_apply]
noncomputable def actualPoint := suppliedPoint a b s t (structured a b s t f E P) ⟨f,E⟩
  (structured_record a b s t f E P)
theorem actualPoint_zero :
    Term.map (eqToHom (SmallUniverse.NativeUnivalence.decode_zero (SmallUniverse.NativeUnivalence.ua a b f E)))
      (Term.reindex (actualPoint a b s t f E P) (endpointSub Ξ false)) = s :=
  suppliedPoint_zero a b s t (structured a b s t f E P) ⟨f,E⟩ (structured_record a b s t f E P)
theorem actualPoint_one :
    Term.map (eqToHom (SmallUniverse.NativeUnivalence.decode_one (SmallUniverse.NativeUnivalence.ua a b f E)))
      (Term.reindex (actualPoint a b s t f E P) (endpointSub Ξ true)) = t :=
  suppliedPoint_one a b s t (structured a b s t f E P) ⟨f,E⟩ (structured_record a b s t f E P)
end Examples.RestrictedGroupNerveComparison.Pointed.GenericField

namespace Examples.RestrictedGroupNerveComparison.Pointed.Correction.FullPointed
open CategoryTheory SquareKit.Cubical.Cartesian StructureIdentity.Native
universe u
variable {Ξ : Context.{u+1}} {A B : Family Ξ}
variable (s : Term A) (t : Term B) (f : A ⟶ B) (E : HomotopyEquivalence f)
variable (P : Term (homogeneousPath B (Term.map f s) t))
noncomputable def endpoint (f : A ⟶ B) (E : HomotopyEquivalence f)
    (P : Term (homogeneousPath B (Term.map f s) t)) :=
  sigmaIntro (EquivalenceFamilies.equivSections A B ⟨f,E⟩)
    (Term.map (suppliedEquivalenceFiberIso .carrier f E s t).inv P)
theorem endpoint_eval {x y : Ξ.Elements} (g : x ⟶ y) (r : (interval Ξ).obj y) :
    ((endpoint s t f E P).val x).2.val.val
      (extendHom (EquivalenceFamilies.equiv A B) g ((endpoint s t f E P).val x).1) r =
      (P.val x).val.val g r := by
  refine (Homotopy.homogeneous_eval_extend (A := EquivalenceFamilies.equiv A B) (B := B) g _ _
    ((EquivalenceFamilies.equivSections A B ⟨f,E⟩).property g)
    ((endpoint s t f E P).val x).2.val r).trans ?_
  exact piInverseValue_map
    (A := interval (total (EquivalenceFamilies.equiv A B)))
    (B := intervalCoefficient (reindex B (projection (EquivalenceFamilies.equiv A B))))
    (pair (𝟙 Ξ) (EquivalenceFamilies.equivSections A B ⟨f,E⟩)) _ g r
end Examples.RestrictedGroupNerveComparison.Pointed.Correction.FullPointed
