import Examples.RestrictedGroupNerveNaturality.Cartesian.ExtensionSubstitution
import SquareKit.Internal.Cubical.CartesianHomotopyLevelTransport

/- IsoBoundary -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryActualPreservationIso
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
noncomputable def fromPointIso {Γ : Context.{u}} {A : Family Γ}
    (c : Contractible A) (a : Term A) (T : Family (total A))
    (R Q : Family (total T)) (I : Family (total (reindex T (pair (𝟙 Γ) a))))
    (i : reindex R (liftSub T (pair (𝟙 Γ) a)) ≅ I)
    (e : Σ f : I ⟶ reindex Q (liftSub T (pair (𝟙 Γ) a)), HomotopyEquivalence f)
    (FA : Filling A) (hFA : FA.Lawful) (FT : Filling T) (hFT : FT.Lawful)
    (FR : Filling R) (hFR : FR.Lawful) (FQ : Filling Q) (hFQ : FQ.Lawful) :
    Σ g : R ⟶ Q, HomotopyEquivalence g :=
  equivalenceFromPoint c a T R Q (i.hom ≫ e.1) (e.2.conjugateIso i (Iso.refl _))
    FA hFA FT hFT FR hFR FQ hFQ
 theorem map_iso {Γ : Context.{u}} {A : Family Γ}
    (c : Contractible A) (a : Term A) (T : Family (total A))
    (R Q : Family (total T)) (I : Family (total (reindex T (pair (𝟙 Γ) a))))
    (i : reindex R (liftSub T (pair (𝟙 Γ) a)) ≅ I)
    (e : Σ f : I ⟶ reindex Q (liftSub T (pair (𝟙 Γ) a)), HomotopyEquivalence f)
    (FA : Filling A) (hFA : FA.Lawful) (FT : Filling T) (hFT : FT.Lawful)
    (FR : Filling R) (hFR : FR.Lawful) (FQ : Filling Q) (hFQ : FQ.Lawful) :
    (fromPointIso c a T R Q I i e FA hFA FT hFT FR hFR FQ hFQ).1 =
      RecoveryMapExtensionSubstitution.mapOf c a T R Q (i.hom ≫ e.1) FA hFA FT hFT FR hFR FQ :=
  RecoveryMapExtensionSubstitution.actual_map c a T R Q (i.hom ≫ e.1)
    (e.2.conjugateIso i (Iso.refl _)) FA hFA FT hFT FR hFR FQ hFQ
end SquareKit.Cubical.Cartesian.RecoveryActualPreservationIso
end

/- ActualPreservation -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryActualPreservation
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a))
noncomputable def seedIso := identityWitnessIso .carrier a s ≪≫ (identityFieldPathIso .carrier a s).symm
noncomputable def seedMap := (seedIso a s).hom ≫ (identityFieldEquivalence .carrier a s).1
noncomputable def mapSection : Term (pi (targetData .carrier a) (maps (preservationWitnesses .carrier a s) (uaFields .carrier a s))) :=
  RecoveryMapExtensionSubstitution.sectionOf (equivalenceTotal a) (carrierPoint a)
    (targetData .carrier a) (preservationWitnesses .carrier a s) (uaFields .carrier a s)
    (seedMap a s) (carrierBaseFilling a) (carrierBaseFilling_lawful a)
    (targetDataFilling .carrier a).1 (targetDataFilling .carrier a).2
    (preservationWitnessesFilling .carrier a s).1 (preservationWitnessesFilling .carrier a s).2
    (uaFieldsFilling .carrier a s).1
theorem map_eq : (preservationFieldsEquivalence .carrier a s).1 = EquivalenceFamilies.decodeMap (app (mapSection a s)) :=
  RecoveryActualPreservationIso.map_iso (equivalenceTotal a) (carrierPoint a)
    (targetData .carrier a) (preservationWitnesses .carrier a s) (uaFields .carrier a s)
    (identityFieldPath .carrier a s) (seedIso a s) (identityFieldEquivalence .carrier a s) (carrierBaseFilling a) (carrierBaseFilling_lawful a)
    (targetDataFilling .carrier a).1 (targetDataFilling .carrier a).2
    (preservationWitnessesFilling .carrier a s).1 (preservationWitnessesFilling .carrier a s).2
    (uaFieldsFilling .carrier a s).1 (uaFieldsFilling .carrier a s).2
end SquareKit.Cubical.Cartesian.RecoveryActualPreservation
end

/- CarrierBase -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryCarrierBase
set_option backward.isDefEq.respectTransparency false
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence StructureIdentity.Native.SIP
universe u
theorem mapSigmaReindex {Γ Δ : Context.{u}} (X : Family Γ) (B : Family (total X))
    (σ : Δ ⟶ Γ) (C : Family (total (reindex X σ)))
    (m : reindex B (liftSub X σ) ⟶ C) (a : Term X)
    (b : Term (reindex B (pair (𝟙 Γ) a))) :
    Term.map (sigmaSecondMap (reindex X σ) m) (Term.reindex (sigmaIntro a b) σ) =
      sigmaIntro (Term.reindex a σ)
        (Term.map (Functor.whiskerLeft (pair (A := reindex X σ) (𝟙 Δ) (Term.reindex a σ)).mapElements m)
          (Term.reindex b σ)) := rfl
 theorem sigmaEquivalencePoint {Γ Δ : Context.{u}} (X : Family Γ)
    (R Q : Family (total X)) (a : Term X) (σ : Δ ⟶ Γ)
    (f : reindex R (pair (𝟙 Γ) a) ⟶ reindex Q (pair (𝟙 Γ) a)) (E : HomotopyEquivalence f) :
    Term.map (Homotopy.sigmaSecondIso (reindex X σ) (equivReindexIso R Q (liftSub X σ))).hom
      (Term.reindex (sigmaIntro a (equivReindexSections R Q (pair (𝟙 Γ) a) ⟨f,E⟩)) σ) =
    sigmaIntro (Term.reindex a σ)
      (equivReindexSections (reindex R (liftSub X σ)) (reindex Q (liftSub X σ))
        (pair (𝟙 Δ) (Term.reindex a σ)) ⟨Functor.whiskerLeft σ.mapElements f, E.reindex σ⟩) := by
  let τ := pair (𝟙 Γ) a
  let τ' := pair (A := reindex X σ) (𝟙 Δ) (Term.reindex a σ)
  let ρ := liftSub X σ
  have h := equivReindexIso_hom_reindex_sections R Q ρ τ'
    (Term.reindex (equivReindexSections R Q τ ⟨f,E⟩) σ)
  have he := equivReindexSections_comp R Q τ σ f E
  have hd : (equivReindexSections R Q (τ' ≫ ρ)).symm
      (Term.reindex (equivReindexSections R Q τ ⟨f,E⟩) σ) =
      ⟨Functor.whiskerLeft σ.mapElements f, E.reindex σ⟩ :=
    (congrArg (equivReindexSections R Q (τ' ≫ ρ)).symm he).trans
      (Equiv.symm_apply_apply _ _)
  have hh := h.trans (congrArg (equivReindexSections (reindex R ρ) (reindex Q ρ) τ') hd)
  exact (mapSigmaReindex X (equiv R Q) σ _ (equivReindexIso R Q ρ).hom a
    (equivReindexSections R Q τ ⟨f,E⟩)).trans
      (congrArg (sigmaIntro (B := equiv (reindex R ρ) (reindex Q ρ)) (Term.reindex a σ)) hh)
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
noncomputable def comparison : reindex (carrierBase a) σ ≅ carrierBase (σ ≫ a) :=
  Homotopy.sigmaSecondIso (SmallUniverse.family Δ)
    (equivReindexIso (liftedDecode (movingSource a))
      (liftedDecode (movingTarget (Γ := Γ))) (liftSub (SmallUniverse.family Γ) σ))
theorem pointOf_reindex
    (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f) :
    Term.map (comparison a σ).hom (Term.reindex (carrierPointOf a ⟨f,E⟩) σ) =
      carrierPointOf (σ ≫ a) ⟨Functor.whiskerLeft σ.mapElements f, E.reindex σ⟩ :=
  sigmaEquivalencePoint (SmallUniverse.family Γ) (liftedDecode (movingSource a))
    (liftedDecode (movingTarget (Γ := Γ))) (term a) σ f E
theorem point_reindex :
    Term.map (comparison a σ).hom (Term.reindex (carrierPoint a) σ) = carrierPoint (σ ≫ a) := by
  have hE : (HomotopyEquivalence.ofIso (Iso.refl (liftedDecode a))
      (NativeDecode.filling a) (NativeDecode.filling_lawful a)).reindex σ =
      HomotopyEquivalence.ofIso (Iso.refl (liftedDecode (σ ≫ a)))
        (NativeDecode.filling (σ ≫ a)) (NativeDecode.filling_lawful (σ ≫ a)) :=
    HomotopyEquivalence.ofIso_reindex (Iso.refl (liftedDecode a))
      (NativeDecode.filling a) (NativeDecode.filling_lawful a) σ
  exact (pointOf_reindex a σ (𝟙 _) (HomotopyEquivalence.ofIso (Iso.refl _)
    (NativeDecode.filling a) (NativeDecode.filling_lawful a))).trans
    (congrArg (carrierPointOf (σ ≫ a)) (Sigma.ext rfl (heq_of_eq hE)))
end SquareKit.Cubical.Cartesian.RecoveryCarrierBase
end

/- WholeExtension -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryEquivalenceWitness
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ : Context.{u}} {A B : Family Γ}
noncomputable def liftPath (s t : Term (equiv A B))
    (p : Term (homogeneousPath (maps A B) (sigmaFst s) (sigmaFst t)))
    (FA : Filling A) (hFA : FA.Lawful) (FB : Filling B) (hFB : FB.Lawful) :
    Term (homogeneousPath (equiv A B) s t) :=
  Term.map (PropositionExtension.pathInverse (isEquiv (universalMap A B)) s t
    (HomotopyLevels.isEquivIsProp (universalMap A B)
      (FA.reindex (projection (maps A B))) (hFA.reindex _)
      (FB.reindex (projection (maps A B))) (hFB.reindex _))
    (mapsFilling FA hFA FB) (mapsFilling_lawful FA hFA FB hFB)
    (isEquivFilling (universalMap A B)
      (FA.reindex (projection (maps A B))) (hFA.reindex _)
      (FB.reindex (projection (maps A B))) (hFB.reindex _))
    (isEquivFilling_lawful (universalMap A B)
      (FA.reindex (projection (maps A B))) (hFA.reindex _)
      (FB.reindex (projection (maps A B))) (hFB.reindex _))) p
noncomputable def ofMapEq
    (e f : Σ g : A ⟶ B, HomotopyEquivalence g) (h : e.1 = f.1)
    (FA : Filling A) (hFA : FA.Lawful) (FB : Filling B) (hFB : FB.Lawful) :
    Term (homogeneousPath (equiv A B) (equivSections A B e) (equivSections A B f)) := by
  have he : sigmaFst (equivSections A B e) = encodeMap e.1 := rfl
  have hf : sigmaFst (equivSections A B f) = encodeMap f.1 := rfl
  have hm := he.trans ((congrArg encodeMap h).trans hf.symm)
  apply liftPath _ _ _ FA hFA FB hFB
  rw [hm]
  exact homogeneousRefl _
end SquareKit.Cubical.Cartesian.RecoveryEquivalenceWitness

namespace SquareKit.Cubical.Cartesian.RecoveryEquivalenceWitness
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ : Context.{u}} {A B : Family Γ}
noncomputable def reindexRecord {Δ : Context.{u}}
    (e : Σ f : A ⟶ B, HomotopyEquivalence f) (σ : Δ ⟶ Γ) :
    Σ f : reindex A σ ⟶ reindex B σ, HomotopyEquivalence f :=
  ⟨Functor.whiskerLeft σ.mapElements e.1, e.2.reindex σ⟩
noncomputable def reindexPath {Δ : Context.{u}}
    (e : Σ f : A ⟶ B, HomotopyEquivalence f) (σ : Δ ⟶ Γ)
    (d : Σ f : reindex A σ ⟶ reindex B σ, HomotopyEquivalence f)
    (h : Functor.whiskerLeft σ.mapElements e.1 = d.1)
    (FA : Filling (reindex A σ)) (hFA : FA.Lawful)
    (FB : Filling (reindex B σ)) (hFB : FB.Lawful) :=
  ofMapEq (reindexRecord e σ) d h FA hFA FB hFB
end SquareKit.Cubical.Cartesian.RecoveryEquivalenceWitness

namespace SquareKit.Cubical.Cartesian.RecoveryNamedExtension
open CategoryTheory EquivalenceFamilies StructuredIdentity.UaComparison RecoveryEquivalenceWitness
universe u
variable {Γ Δ : Context.{u}} {D : Family Γ}
variable (c : Contractible D) (a : Term D)
    (T : Family (total D)) (R Q : Family (total T))
    (f : reindex R (liftSub T (pair (𝟙 Γ) a)) ⟶ reindex Q (liftSub T (pair (𝟙 Γ) a)))
    (E : HomotopyEquivalence f)
    (FD : Filling D) (hFD : FD.Lawful) (FT : Filling T) (hFT : FT.Lawful)
    (FR : Filling R) (hFR : FR.Lawful) (FQ : Filling Q) (hFQ : FQ.Lawful) (σ : Δ ⟶ Γ)
noncomputable def sourceRecord : Σ g : R ⟶ Q, HomotopyEquivalence g :=
  equivalenceFromPoint c a T R Q f E FD hFD FT hFT FR hFR FQ hFQ
noncomputable def targetRecord :
    Σ g : reindex R (liftSub T (liftSub D σ)) ⟶ reindex Q (liftSub T (liftSub D σ)), HomotopyEquivalence g :=
  equivalenceFromPoint (c.reindex σ) (Term.reindex a σ) (reindex T (liftSub D σ))
    (reindex R (liftSub T (liftSub D σ))) (reindex Q (liftSub T (liftSub D σ)))
    (Functor.whiskerLeft (liftSub (reindex T (pair (𝟙 Γ) a)) σ).mapElements f)
    (E.reindex (liftSub (reindex T (pair (𝟙 Γ) a)) σ))
    (FD.reindex σ) (hFD.reindex σ) (FT.reindex (liftSub D σ)) (hFT.reindex _)
    (FR.reindex (liftSub T (liftSub D σ))) (hFR.reindex _)
    (FQ.reindex (liftSub T (liftSub D σ))) (hFQ.reindex _)
theorem map_square :
    Functor.whiskerLeft (liftSub T (liftSub D σ)).mapElements
      (sourceRecord c a T R Q f E FD hFD FT hFT FR hFR FQ hFQ).1 =
      (targetRecord c a T R Q f E FD hFD FT hFT FR hFR FQ hFQ σ).1 :=
  RecoveryMapExtensionSubstitution.actual_map_reindex c a T R Q f E FD hFD FT hFT FR hFR FQ hFQ σ
noncomputable def wholePath :=
  reindexPath (sourceRecord c a T R Q f E FD hFD FT hFT FR hFR FQ hFQ) (liftSub T (liftSub D σ))
    (targetRecord c a T R Q f E FD hFD FT hFT FR hFR FQ hFQ σ)
    (map_square c a T R Q f E FD hFD FT hFT FR hFR FQ hFQ σ)
    (FR.reindex (liftSub T (liftSub D σ))) (hFR.reindex _)
    (FQ.reindex (liftSub T (liftSub D σ))) (hFQ.reindex _)
end SquareKit.Cubical.Cartesian.RecoveryNamedExtension
end

/- ExtensionChoices -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryIntervalSections
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ : Context.{u}} {Q : Family (total (interval Γ))}
noncomputable def compareSections (F : Filling Q) (hF : F.Lawful)
    (s t : Term Q)
    (h : Term.reindex s (endpointSub Γ false) = Term.reindex t (endpointSub Γ false)) :
    Term (homogeneousPath Q s t) := by
  let P := homogeneousPath Q s t
  let FP := pathFilling (F.reindex (projection (interval (total (interval Γ)))))
    (hF.reindex _) s t
  let i := homogeneousReindexIso Q s t (endpointSub Γ false)
  let p : Term (homogeneousPath (reindex Q (endpointSub Γ false))
      (Term.reindex s (endpointSub Γ false)) (Term.reindex t (endpointSub Γ false))) := by
    rw [h]
    exact homogeneousRefl _
  let cap : Term (reindex P (endpointSub Γ false)) := Term.map i.inv p
  exact FP.fill (𝟙 _) Subcontext.bot (endpoint Γ false) (IntervalTransport.emptyBox (A := _) (endpoint _ false) cap)
noncomputable def compareFillers {Ξ : Context.{u}} {A : Family Ξ}
    (F G : Filling A) (hF : F.Lawful) (hG : G.Lawful)
    (p : total (interval Γ) ⟶ Ξ) (φ : Subcontext Γ) (b : OpenBox (reindex A p) φ (endpoint Γ false)) :
    Term (homogeneousPath (reindex A p) (F.fill p φ (endpoint Γ false) b) (G.fill p φ (endpoint Γ false) b)) :=
  compareSections (F.reindex p) (hF.reindex p) _ _
    ((hF.fills p φ (endpoint Γ false) b).1.trans (hG.fills p φ (endpoint Γ false) b).1.symm)
end SquareKit.Cubical.Cartesian.RecoveryIntervalSections

namespace SquareKit.Cubical.Cartesian.RecoveryIdentityFillingChoice
open CategoryTheory EquivalenceFamilies StructuredIdentity
universe u
variable {Γ : Context.{u}}
def convertPath {Q R : Family Γ} (h : Q = R) (s t : Term Q)
    (p : Term (homogeneousPath Q s t)) :
    Term (homogeneousPath R (Term.convert h s) (Term.convert h t)) := by
  subst R
  exact p
variable (A : Family Γ) (a : Term A) (R : Family (total A))
    (r : Term (reindex R (pair (𝟙 Γ) a)))
    (F G : Filling R) (hF : F.Lawful) (hG : G.Lawful)
noncomputable def linePath :
    Term (homogeneousPath (reindex R (IdentitySystem.evaluation A a))
      (IdentitySystem.line A a R r F) (IdentitySystem.line A a R r G)) :=
  RecoveryIntervalSections.compareFillers F G hF hG (IdentitySystem.evaluation A a)
    Subcontext.bot (IntervalTransport.emptyBox (A := _) (endpoint _ false) (IdentitySystem.cap A a R r))
noncomputable def mapPath :
    let P := IdentitySystem.paths A a
    Term (homogeneousPath (reindex R (projection P))
      (Term.map (Functor.whiskerLeft (projection P).mapElements (IdentitySystem.map A a R r F)) (generic P))
      (Term.map (Functor.whiskerLeft (projection P).mapElements (IdentitySystem.map A a R r G)) (generic P))) := by
  let h := congrArg (reindex R) (IdentitySystem.evaluation_one A a)
  exact convertPath h _ _
    (homogeneousReindex (linePath A a R r F G hF hG) (endpointSub _ true))
end SquareKit.Cubical.Cartesian.RecoveryIdentityFillingChoice

namespace SquareKit.Cubical.Cartesian.RecoveryExtensionChoices
open CategoryTheory EquivalenceFamilies StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u}} {A : Family Γ}
noncomputable def motiveFillers
    (c : Contractible A) (a : Term A) (Q : Family (total A))
    (q : Term (reindex Q (pair (𝟙 Γ) a)))
    (FA : Filling A) (hFA : FA.Lawful) (F G : Filling Q) (hF : F.Lawful) (hG : G.Lawful) :
    Term (homogeneousPath Q (extendSection c a Q q FA hFA F) (extendSection c a Q q FA hFA G)) := by
  let π := projection A
  let p := HomotopyLevels.pathOfContractible (c.reindex π) (FA.reindex π) (hFA.reindex π)
    (Term.reindex a π) (generic A)
  exact homogeneousReindex (RecoveryIdentityFillingChoice.mapPath A a Q q F G hF hG)
    (pair (A := IdentitySystem.paths A a) (𝟙 _) p)
noncomputable def baseChoices
    (c d : Contractible A) (a : Term A) (Q : Family (total A))
    (q : Term (reindex Q (pair (𝟙 Γ) a)))
    (FA GA : Filling A) (hFA : FA.Lawful) (hGA : GA.Lawful) (FQ : Filling Q) :
    Term (homogeneousPath Q (extendSection c a Q q FA hFA FQ)
      (extendSection d a Q q GA hGA FQ)) := by
  let π := projection A
  let x := Term.reindex a π
  let y := generic A
  let F := FA.reindex π
  let hF := hFA.reindex π
  let p := HomotopyLevels.pathOfContractible (c.reindex π) F hF x y
  let r := HomotopyLevels.pathOfContractible (d.reindex π) (GA.reindex π) (hGA.reindex π) x y
  let FP := pathFilling (F.reindex (projection (interval _))) (hF.reindex _) x y
  let hFP := pathFilling_lawful (F.reindex (projection (interval _))) (hF.reindex _) x y
  let h := HomotopyLevels.pathOfContractible
    (HomotopyLevels.pathContractible (c.reindex π) F hF x y) FP hFP p r
  exact homogeneousPathMap (IdentitySystem.map A a Q q FQ) h
noncomputable def compare
    (c d : Contractible A) (a : Term A) (Q : Family (total A))
    (q : Term (reindex Q (pair (𝟙 Γ) a)))
    (FA GA : Filling A) (hFA : FA.Lawful) (hGA : GA.Lawful)
    (F G : Filling Q) (hF : F.Lawful) (hG : G.Lawful) :
    Term (homogeneousPath Q (extendSection c a Q q FA hFA F)
      (extendSection d a Q q GA hGA G)) :=
  homogeneousConcat F hF (baseChoices c d a Q q FA GA hFA hGA F)
    (motiveFillers d a Q q GA hGA F G hF hG)
end SquareKit.Cubical.Cartesian.RecoveryExtensionChoices
end

/- TransportHelpers -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian
open CategoryTheory
universe u
theorem OpenBox.hext {Δ : Context.{u}} {A B : Family (total (interval Δ))}
    (e : A = B) {φ : Subcontext Δ} {r : Term (interval Δ)} {b : OpenBox A φ r} {c : OpenBox B φ r}
    (ht : ∀ x h, HEq (b.tube.val x h) (c.tube.val x h))
    (hb : ∀ x, HEq (b.base.val x) (c.base.val x)) : HEq b c := by
  cases e
  apply heq_of_eq
  apply OpenBox.ext
  · exact PartialSection.ext (fun x h => eq_of_heq (ht x h))
  · exact Term.ext (fun x => eq_of_heq (hb x))
theorem Filling.fill_heq {Γ Δ : Context.{u}} {A : Family Γ} (F : Filling A)
    {p q : total (interval Δ) ⟶ Γ} (e : p = q)
    {φ : Subcontext Δ} {r : Term (interval Δ)} {b : OpenBox (Cartesian.reindex A p) φ r}
    {c : OpenBox (Cartesian.reindex A q) φ r} (h : HEq b c) :
    HEq (F.fill p φ r b) (F.fill q φ r c) := by
  cases e
  cases h
  rfl
theorem Term.val_heq_of_heq {Δ : Context.{u}} {A B : Family Δ}
    (e : A = B) {a : Term A} {b : Term B} (h : HEq a b)
    {x y : Δ.Elements} (hxy : x = y) : HEq (a.val x) (b.val y) := by
  cases e
  cases h
  cases hxy
  rfl
abbrev Contractible.transport {Γ : Context.{u}} {A B : Family Γ} (c : Contractible A) (e : A ≅ B) :=
  Contractible.map e c
end SquareKit.Cubical.Cartesian
end

/- IdentityBaseMap -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryIdentityBaseMap
set_option backward.isDefEq.respectTransparency false
open CategoryTheory EquivalenceFamilies StructuredIdentity
universe u
variable {Γ : Context.{u}} (A B : Family Γ) (f : A ⟶ B) (a : Term A)
def baseMap : total A ⟶ total B := PiDomain.baseMap f
def pathBase : total (IdentitySystem.paths A a) ⟶ total B :=
  projection (IdentitySystem.paths A a) ≫ baseMap A B f
def pathSection : Term (reindex (IdentitySystem.paths B (Term.map f a)) (pathBase A B f a)) :=
  Term.map (homogeneousReindexIso (reindex B (projection B))
    ((Term.reindex (Term.map f a) (projection B))) (generic B) (pathBase A B f a)).inv
    (homogeneousPathMap (Functor.whiskerLeft (IdentitySystem.base A a).mapElements f)
      (IdentitySystem.genericPath A a))
def pathTotal : total (IdentitySystem.paths A a) ⟶ total (IdentitySystem.paths B (Term.map f a)) :=
  pair (pathBase A B f a) (pathSection A B f a)
theorem genericPath :
    homogeneousReindex (IdentitySystem.genericPath B (Term.map f a)) (pathTotal A B f a) =
      homogeneousPathMap (Functor.whiskerLeft (IdentitySystem.base A a).mapElements f)
        (IdentitySystem.genericPath A a) := by
  exact Term.map_iso_roundtrip
    (homogeneousReindexIso (reindex B (projection B))
      ((Term.reindex (Term.map f a) (projection B))) (generic B) (pathBase A B f a)).symm _
theorem evaluation :
    liftSub (interval (total (IdentitySystem.paths B (Term.map f a)))) (pathTotal A B f a) ≫
      IdentitySystem.evaluation B (Term.map f a) =
    IdentitySystem.evaluation A a ≫ baseMap A B f := by
  ext I z
  apply congrArg (Sigma.mk _)
  exact congrArg (fun t => t.val ((total (interval (total (IdentitySystem.paths A a)))).elementsMk I z))
    (congrArg pathApp (genericPath A B f a))
variable (Q : Family (total B))
    (q : Term (reindex Q (pair (𝟙 Γ) (Term.map f a)))) (F : Filling Q) (hF : F.Lawful)
theorem cap_heq {Ξ : Context.{u}} (X : Family Ξ) (x : Term X)
    (R : Family (total X)) (r : Term (reindex R (pair (𝟙 Ξ) x)))
    (z : (total (IdentitySystem.paths X x)).Elements) :
    HEq ((IdentitySystem.cap X x R r).val z) (r.val ((IdentitySystem.base X x).mapElements.obj z)) :=
  Term.convert_val_heq _ _ _
include hF in
theorem line_heq :
    HEq ((Term.reindex (IdentitySystem.line B (Term.map f a) Q q F) (liftSub (interval (total (IdentitySystem.paths B (Term.map f a)))) (pathTotal A B f a))))
      (IdentitySystem.line A a (reindex Q (baseMap A B f)) q (F.reindex (baseMap A B f))) := by
  let κ := pathTotal A B f a
  let b := IntervalTransport.emptyBox (A := (reindex Q (IdentitySystem.evaluation B (Term.map f a)))) (endpoint _ false)
    (IdentitySystem.cap B (Term.map f a) Q q)
  let d := IntervalTransport.emptyBox (A := (reindex (reindex Q (baseMap A B f)) (IdentitySystem.evaluation A a))) (endpoint _ false)
    (IdentitySystem.cap A a (reindex Q (baseMap A B f)) q)
  have he := evaluation A B f a
  have hb : HEq (b.reindex κ) d := by
    apply OpenBox.hext (congrArg (reindex Q) he)
    · intro x hx
      exact False.elim hx
    · intro x
      exact (cap_heq B (Term.map f a) Q q (κ.mapElements.obj x)).trans
        (cap_heq A a (reindex Q (baseMap A B f)) q x).symm
  exact (heq_of_eq (hF.uniform (IdentitySystem.evaluation B (Term.map f a))
    Subcontext.bot (endpoint _ false) b κ).symm).trans (F.fill_heq he hb)
theorem map_heq {Ξ : Context.{u}} (X : Family Ξ) (x : Term X)
    (R : Family (total X)) (r : Term (reindex R (pair (𝟙 Ξ) x))) (FR : Filling R)
    (z : (total X).Elements) (p : (IdentitySystem.paths X x).obj z) :
    HEq ((IdentitySystem.map X x R r FR).app z p)
      ((IdentitySystem.line X x R r FR).val
        ((endpointSub _ true).mapElements.obj (extendObj (IdentitySystem.paths X x) z p))) :=
  Term.convert_val_heq _ _ _
include hF in
theorem map_sections :
    Term.map (Functor.whiskerLeft (projection (IdentitySystem.paths A a)).mapElements
      (IdentitySystem.map A a (reindex Q (baseMap A B f)) q (F.reindex (baseMap A B f))))
      (generic (IdentitySystem.paths A a)) =
    Term.map (Functor.whiskerLeft (pathBase A B f a).mapElements
      (IdentitySystem.map B (Term.map f a) Q q F)) (pathSection A B f a) := by
  apply Term.ext
  intro x
  let z := (endpointSub (total (IdentitySystem.paths A a)) true).mapElements.obj x
  have hv := Term.val_heq_of_heq (congrArg (reindex Q) (evaluation A B f a))
    (line_heq A B f a Q q F hF) (x := z) rfl
  apply eq_of_heq
  exact (map_heq A a (reindex Q (baseMap A B f)) q (F.reindex (baseMap A B f))
    ((projection (IdentitySystem.paths A a)).mapElements.obj x) ((generic (IdentitySystem.paths A a)).val x)).trans
      (hv.symm.trans (map_heq B (Term.map f a) Q q F ((pathBase A B f a).mapElements.obj x)
        ((pathSection A B f a).val x)).symm)
include hF in
theorem map_sections_at (p : Term (IdentitySystem.paths A a)) :
    Term.map (IdentitySystem.map A a (reindex Q (baseMap A B f)) q (F.reindex (baseMap A B f))) p =
      Term.map (Functor.whiskerLeft (baseMap A B f).mapElements (IdentitySystem.map B (Term.map f a) Q q F))
        ((Term.reindex (pathSection A B f a) (pair (A := IdentitySystem.paths A a) (𝟙 _) p))) :=
  congrArg (fun t => (Term.reindex t (pair (A := IdentitySystem.paths A a) (𝟙 _) p))) (map_sections A B f a Q q F hF)
noncomputable def compareMaps
    (d : Contractible B) (FB : Filling B) (hFB : FB.Lawful)
    (p : Term (IdentitySystem.paths A a))
    (r : Term (reindex (IdentitySystem.paths B (Term.map f a)) (baseMap A B f))) :
    Term (homogeneousPath (reindex Q (baseMap A B f))
      (Term.map (IdentitySystem.map A a (reindex Q (baseMap A B f)) q (F.reindex (baseMap A B f))) p)
      (Term.map (Functor.whiskerLeft (baseMap A B f).mapElements (IdentitySystem.map B (Term.map f a) Q q F)) r)) := by
  let πA := projection A
  let πB := projection B
  let σ := pair (A := IdentitySystem.paths A a) (𝟙 (total A)) p
  let p' := (Term.reindex (pathSection A B f a) σ)
  let i := homogeneousReindexIso (reindex B πB) ((Term.reindex (Term.map f a) πB)) (generic B) (baseMap A B f)
  let cp := (HomotopyLevels.pathContractible (d.reindex πA) (FB.reindex πA) (hFB.reindex πA)
    ((Term.reindex (Term.map f a) πA)) (Term.map (Functor.whiskerLeft πA.mapElements f) (generic A))).transport i.symm
  let FP := ((pathFilling ((FB.reindex πB).reindex (projection (interval (total B))))
    ((hFB.reindex πB).reindex _) ((Term.reindex (Term.map f a) πB)) (generic B)).reindex (baseMap A B f))
  let hFP := ((pathFilling_lawful ((FB.reindex πB).reindex (projection (interval (total B))))
    ((hFB.reindex πB).reindex _) ((Term.reindex (Term.map f a) πB)) (generic B)).reindex (baseMap A B f))
  rw [map_sections_at A B f a Q q F hF p]
  exact homogeneousPathMap
    (Functor.whiskerLeft (baseMap A B f).mapElements (IdentitySystem.map B (Term.map f a) Q q F))
    (HomotopyLevels.pathOfContractible cp FP hFP p' r)
noncomputable def extensionPath
    (c : Contractible A) (d : Contractible B)
    (FA : Filling A) (hFA : FA.Lawful) (FB : Filling B) (hFB : FB.Lawful) :=
  compareMaps A B f a Q q F hF d FB hFB
    (HomotopyLevels.pathOfContractible (c.reindex (projection A)) (FA.reindex (projection A))
      (hFA.reindex _) ((Term.reindex a (projection A))) (generic A))
    ((Term.reindex (HomotopyLevels.pathOfContractible (d.reindex (projection B)) (FB.reindex (projection B))
      (hFB.reindex _) ((Term.reindex (Term.map f a) (projection B))) (generic B)) (baseMap A B f)))
end SquareKit.Cubical.Cartesian.RecoveryIdentityBaseMap
end

/- SIPData -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoverySigmaData
set_option backward.isDefEq.respectTransparency false
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ Δ : Context.{u}} (X : Family Γ) (R Q : Family (total X)) (σ : Δ ⟶ Γ)
abbrev oldBase := sigma X (equiv R Q)
abbrev newBase := sigma (reindex X σ) (equiv (reindex R (liftSub X σ)) (reindex Q (liftSub X σ)))
def unpack : total (oldBase X R Q) ⟶ total (equiv R Q) := FiberwiseHomotopyRetracts.totalPoint
def oldSub : total (reindex (oldBase X R Q) σ) ⟶ total (oldBase X R Q) := liftSub (oldBase X R Q) σ
noncomputable def newSub : total (reindex (oldBase X R Q) σ) ⟶ total (newBase X R Q σ) :=
 PiDomain.baseMap (Homotopy.sigmaSecondIso (reindex X σ) (equivReindexIso R Q (liftSub X σ))).hom
abbrev oldProjection := oldSub X R Q σ ≫ unpack X R Q ≫ projection (equiv R Q)
noncomputable abbrev newProjection := newSub X R Q σ ≫ unpack (reindex X σ) (reindex R (liftSub X σ)) (reindex Q (liftSub X σ)) ≫ projection (equiv (reindex R (liftSub X σ)) (reindex Q (liftSub X σ)))
noncomputable def oldDecoded :=
 (equivReindexSections R Q (oldProjection X R Q σ)).symm
  ((Term.reindex ((Term.reindex (generic (equiv R Q)) (unpack X R Q))) (oldSub X R Q σ)))
noncomputable def mappedRaw : Term (reindex
    (equiv (reindex R (liftSub X σ)) (reindex Q (liftSub X σ))) (newProjection X R Q σ)) :=
 Term.map (Functor.whiskerLeft (newProjection X R Q σ).mapElements (equivReindexIso R Q (liftSub X σ)).hom)
  ((Term.reindex ((Term.reindex (generic (equiv R Q)) (unpack X R Q))) (oldSub X R Q σ)))
noncomputable def mappedDecoded :
    Σ f : reindex R (oldProjection X R Q σ) ⟶ reindex Q (oldProjection X R Q σ), HomotopyEquivalence f :=
 (equivReindexSections (reindex R (liftSub X σ)) (reindex Q (liftSub X σ)) (newProjection X R Q σ)).symm (mappedRaw X R Q σ)
theorem decoded : mappedDecoded X R Q σ = oldDecoded X R Q σ := by
 let ρ := liftSub X σ
 let τ := newProjection X R Q σ
 let s := (Term.reindex ((Term.reindex (generic (equiv R Q)) (unpack X R Q))) (oldSub X R Q σ))
 have h := congrArg (equivReindexSections (reindex R ρ) (reindex Q ρ) τ).symm
   (equivReindexIso_hom_reindex_sections R Q ρ τ s)
 exact h.trans ((equivReindexSections (reindex R ρ) (reindex Q ρ) τ).symm_apply_apply
   ((equivReindexSections R Q (τ ≫ ρ)).symm s))
end SquareKit.Cubical.Cartesian.RecoverySigmaData

namespace SquareKit.Cubical.Cartesian.RecoverySIPData
set_option backward.isDefEq.respectTransparency false
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence StructureIdentity.Native.SIP
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
def oldSub : total (reindex (carrierBase a) σ) ⟶ total (carrierBase a) := liftSub (carrierBase a) σ
noncomputable def newSub : total (reindex (carrierBase a) σ) ⟶ total (carrierBase (σ ≫ a)) :=
  PiDomain.baseMap (RecoveryCarrierBase.comparison a σ).hom
theorem source_eq : reindex (sourceCarrier a) (oldSub a σ) =
    reindex (sourceCarrier (σ ≫ a)) (newSub a σ) := rfl
theorem target_eq : reindex (targetCarrier a) (oldSub a σ) =
    reindex (targetCarrier (σ ≫ a)) (newSub a σ) := rfl
theorem targetData_eq : reindex (targetData .carrier a) (oldSub a σ) =
    reindex (targetData .carrier (σ ≫ a)) (newSub a σ) := rfl
noncomputable def sourceRecord :
    Σ f : reindex (sourceCarrier a) (oldSub a σ) ⟶ reindex (targetCarrier a) (oldSub a σ), HomotopyEquivalence f :=
  ⟨Functor.whiskerLeft (oldSub a σ).mapElements (carrierEquivalence a).1,
    (carrierEquivalence a).2.reindex (oldSub a σ)⟩
noncomputable def targetRecord :
    Σ f : reindex (sourceCarrier a) (oldSub a σ) ⟶ reindex (targetCarrier a) (oldSub a σ), HomotopyEquivalence f :=
  ⟨Functor.whiskerLeft (newSub a σ).mapElements (carrierEquivalence (σ ≫ a)).1,
    (carrierEquivalence (σ ≫ a)).2.reindex (newSub a σ)⟩
noncomputable def oldDecoded :
    Σ f : reindex (sourceCarrier a) (oldSub a σ) ⟶ reindex (targetCarrier a) (oldSub a σ), HomotopyEquivalence f :=
  (equivReindexSections (liftedDecode (movingSource a)) (liftedDecode (movingTarget (Γ := Γ)))
    (oldSub a σ ≫ carrierProjection a)).symm
    ((Term.reindex ((Term.reindex (generic (basedEquivalences a)) (unpackCarriers a))) (oldSub a σ)))
noncomputable def newDecoded :
    Σ f : reindex (sourceCarrier a) (oldSub a σ) ⟶ reindex (targetCarrier a) (oldSub a σ), HomotopyEquivalence f :=
  (equivReindexSections (liftedDecode (movingSource (σ ≫ a))) (liftedDecode (movingTarget (Γ := Δ)))
    (newSub a σ ≫ carrierProjection (σ ≫ a))).symm
    ((Term.reindex ((Term.reindex (generic (basedEquivalences (σ ≫ a))) (unpackCarriers (σ ≫ a)))) (newSub a σ)))
theorem oldDecoded_eq : oldDecoded a σ = sourceRecord a σ :=
  StructureIdentity.Native.equivReindexSections_symm_reindex
    (liftedDecode (movingSource a)) (liftedDecode (movingTarget (Γ := Γ)))
    (carrierProjection a) (oldSub a σ) ((Term.reindex (generic (basedEquivalences a)) (unpackCarriers a)))
theorem newDecoded_eq : newDecoded a σ = targetRecord a σ :=
  StructureIdentity.Native.equivReindexSections_symm_reindex
    (liftedDecode (movingSource (σ ≫ a))) (liftedDecode (movingTarget (Γ := Δ)))
    (carrierProjection (σ ≫ a)) (newSub a σ)
    ((Term.reindex (generic (basedEquivalences (σ ≫ a))) (unpackCarriers (σ ≫ a))))
noncomputable def mappedRaw : Term (reindex (basedEquivalences (σ ≫ a))
    (newSub a σ ≫ carrierProjection (σ ≫ a))) :=
  Term.map (Functor.whiskerLeft (newSub a σ ≫ carrierProjection (σ ≫ a)).mapElements
    (equivReindexIso (liftedDecode (movingSource a)) (liftedDecode (movingTarget (Γ := Γ)))
      (liftSub (SmallUniverse.family Γ) σ)).hom)
    ((Term.reindex ((Term.reindex (generic (basedEquivalences a)) (unpackCarriers a))) (oldSub a σ)))
noncomputable def mappedDecoded :
    Σ f : reindex (sourceCarrier a) (oldSub a σ) ⟶ reindex (targetCarrier a) (oldSub a σ), HomotopyEquivalence f :=
  (equivReindexSections (liftedDecode (movingSource (σ ≫ a))) (liftedDecode (movingTarget (Γ := Δ)))
    (newSub a σ ≫ carrierProjection (σ ≫ a))).symm (mappedRaw a σ)
theorem mappedRaw_eq : mappedRaw a σ =
    (Term.reindex ((Term.reindex (generic (basedEquivalences (σ ≫ a))) (unpackCarriers (σ ≫ a)))) (newSub a σ)) := by
  apply Term.ext
  intro x
  rfl
theorem mappedDecoded_eq_new : mappedDecoded a σ = newDecoded a σ :=
  congrArg (equivReindexSections (liftedDecode (movingSource (σ ≫ a))) (liftedDecode (movingTarget (Γ := Δ)))
    (newSub a σ ≫ carrierProjection (σ ≫ a))).symm (mappedRaw_eq a σ)
noncomputable def genericOld := RecoverySigmaData.oldDecoded (SmallUniverse.family Γ)
    (liftedDecode (movingSource a)) (liftedDecode (movingTarget (Γ := Γ))) σ
noncomputable def genericNew := RecoverySigmaData.mappedDecoded (SmallUniverse.family Γ)
    (liftedDecode (movingSource a)) (liftedDecode (movingTarget (Γ := Γ))) σ
theorem genericOld_eq : genericOld a σ = oldDecoded a σ := rfl
noncomputable def genericRaw := RecoverySigmaData.mappedRaw (SmallUniverse.family Γ)
    (liftedDecode (movingSource a)) (liftedDecode (movingTarget (Γ := Γ))) σ
theorem genericRaw_eq : genericRaw a σ = mappedRaw a σ := by
  apply Term.ext
  intro x
  rfl
theorem decodeFunctions :
    (equivReindexSections (reindex (liftedDecode (movingSource a)) (liftSub (SmallUniverse.family Γ) σ))
      (reindex (liftedDecode (movingTarget (Γ := Γ))) (liftSub (SmallUniverse.family Γ) σ))
      (RecoverySigmaData.newProjection (SmallUniverse.family Γ)
        (liftedDecode (movingSource a)) (liftedDecode (movingTarget (Γ := Γ))) σ)).symm =
    (equivReindexSections (liftedDecode (movingSource (σ ≫ a)))
      (liftedDecode (movingTarget (Γ := Δ)))
      (newSub a σ ≫ carrierProjection (σ ≫ a))).symm := by
  congr 2
theorem genericNew_eq : genericNew a σ = mappedDecoded a σ :=
  (Equiv.congr_fun (decodeFunctions a σ) (genericRaw a σ)).trans
    (congrArg (equivReindexSections (liftedDecode (movingSource (σ ≫ a)))
      (liftedDecode (movingTarget (Γ := Δ)))
      (newSub a σ ≫ carrierProjection (σ ≫ a))).symm (genericRaw_eq a σ))
theorem generic_eq : genericNew a σ = genericOld a σ :=
  RecoverySigmaData.decoded (SmallUniverse.family Γ)
    (liftedDecode (movingSource a)) (liftedDecode (movingTarget (Γ := Γ))) σ
theorem mappedDecoded_eq_old : mappedDecoded a σ = oldDecoded a σ :=
  (genericNew_eq a σ).symm.trans ((generic_eq a σ).trans (genericOld_eq a σ))
theorem decoded_bridge : oldDecoded a σ = newDecoded a σ :=
  (mappedDecoded_eq_old a σ).symm.trans (mappedDecoded_eq_new a σ)
theorem records : sourceRecord a σ = targetRecord a σ :=
  (oldDecoded_eq a σ).symm.trans ((decoded_bridge a σ).trans (newDecoded_eq a σ))
end SquareKit.Cubical.Cartesian.RecoverySIPData
end

/- PointedFields -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryPointedFields
set_option backward.isDefEq.respectTransparency false
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence StructureIdentity.Native StructureIdentity.Native.SIP
universe u v
theorem record_comp {Ξ Ω Θ : Context.{v}} {A B : Family Ξ}
    (e : Σ f : A ⟶ B, HomotopyEquivalence f) (σ : Ω ⟶ Ξ) (τ : Θ ⟶ Ω) :
    RecoveryEquivalenceWitness.reindexRecord (RecoveryEquivalenceWitness.reindexRecord e σ) τ =
      RecoveryEquivalenceWitness.reindexRecord e (τ ≫ σ) :=
  Sigma.ext rfl (heq_of_eq (e.2.reindex_comp σ τ))
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
def oldFields := liftSub (targetData .carrier a) (RecoverySIPData.oldSub a σ)
noncomputable def newFields : total (reindex (targetData .carrier a) (RecoverySIPData.oldSub a σ)) ⟶
    total (targetData .carrier (σ ≫ a)) :=
  liftSub (targetData .carrier (σ ≫ a)) (RecoverySIPData.newSub a σ)
variable (s : Term (liftedDecode a))
theorem source_eq : (Term.reindex (sourceStructure .carrier a s) (oldFields a σ)) =
    (Term.reindex (sourceStructure .carrier (σ ≫ a) (Term.reindex s σ)) (newFields a σ)) := rfl
theorem target_eq : (Term.reindex (targetStructure .carrier a) (oldFields a σ)) =
    (Term.reindex (targetStructure .carrier (σ ≫ a)) (newFields a σ)) := rfl
theorem map_eq :
    Functor.whiskerLeft (oldFields a σ ≫ projection (targetData .carrier a)).mapElements (carrierEquivalence a).1 =
    Functor.whiskerLeft (newFields a σ ≫ projection (targetData .carrier (σ ≫ a))).mapElements
      (carrierEquivalence (σ ≫ a)).1 :=
  congrArg (fun f => Functor.whiskerLeft
    (projection (reindex (targetData .carrier a) (RecoverySIPData.oldSub a σ))).mapElements f)
    (congrArg Sigma.fst (RecoverySIPData.records a σ))
theorem mappedSource_eq :
    Term.map (Functor.whiskerLeft (oldFields a σ ≫ projection (targetData .carrier a)).mapElements
      (carrierEquivalence a).1) ((Term.reindex (sourceStructure .carrier a s) (oldFields a σ))) =
    Term.map (Functor.whiskerLeft (newFields a σ ≫ projection (targetData .carrier (σ ≫ a))).mapElements
      (carrierEquivalence (σ ≫ a)).1)
      ((Term.reindex (sourceStructure .carrier (σ ≫ a) (Term.reindex s σ)) (newFields a σ))) :=
  congrArg₂ (fun f z => Term.map f z) (map_eq a σ) (source_eq a σ s)
noncomputable def preservationIso :
    reindex (preservationWitnesses .carrier a s) (oldFields a σ) ≅
    reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ)) (newFields a σ) := by
  let π := projection (targetData .carrier a)
  let π' := projection (targetData .carrier (σ ≫ a))
  let j₀ := preservesReindexIso .carrier
    (Functor.whiskerLeft π.mapElements (carrierEquivalence a).1)
    (Functor.whiskerLeft π.mapElements (carrierEquivalence a).2.selectedInverse)
    (sourceStructure .carrier a s) (targetStructure .carrier a) (oldFields a σ)
  let j₁ := preservesReindexIso .carrier
    (Functor.whiskerLeft π'.mapElements (carrierEquivalence (σ ≫ a)).1)
    (Functor.whiskerLeft π'.mapElements (carrierEquivalence (σ ≫ a)).2.selectedInverse)
    (sourceStructure .carrier (σ ≫ a) (Term.reindex s σ)) (targetStructure .carrier (σ ≫ a)) (newFields a σ)
  exact j₀ ≪≫ eqToIso (congrArg₂ (fun l r => homogeneousPath _ l r)
    (mappedSource_eq a σ s) (target_eq a σ)) ≪≫ j₁.symm
theorem fieldRecords :
    RecoveryEquivalenceWitness.reindexRecord
      (RecoveryEquivalenceWitness.reindexRecord (carrierEquivalence a) (projection (targetData .carrier a)))
      (oldFields a σ) =
    RecoveryEquivalenceWitness.reindexRecord
      (RecoveryEquivalenceWitness.reindexRecord (carrierEquivalence (σ ≫ a)) (projection (targetData .carrier (σ ≫ a))))
      (newFields a σ) := by
  let π := projection (reindex (targetData .carrier a) (RecoverySIPData.oldSub a σ))
  have h := congrArg (fun e => RecoveryEquivalenceWitness.reindexRecord e π) (RecoverySIPData.records a σ)
  have h₀ := (record_comp (carrierEquivalence a) (projection (targetData .carrier a)) (oldFields a σ)).trans
    (record_comp (carrierEquivalence a) (RecoverySIPData.oldSub a σ) π).symm
  have h₁ := (record_comp (carrierEquivalence (σ ≫ a)) (projection (targetData .carrier (σ ≫ a))) (newFields a σ)).trans
    (record_comp (carrierEquivalence (σ ≫ a)) (RecoverySIPData.newSub a σ) π).symm
  exact h₀.trans (h.trans h₁.symm)
noncomputable def oldUa := SmallUniverse.NativeUnivalence.reindexPath (uaPath .carrier a s) (oldFields a σ)
noncomputable def newUa : Term (paths (oldFields a σ ≫ sourceCode .carrier a)
    (oldFields a σ ≫ targetCode .carrier a)) :=
  SmallUniverse.NativeUnivalence.reindexPath (uaPath .carrier (σ ≫ a) (Term.reindex s σ)) (newFields a σ)
noncomputable def oldRecord :
    Σ f : liftedDecode (oldFields a σ ≫ sourceCode .carrier a) ⟶
      liftedDecode (oldFields a σ ≫ targetCode .carrier a), HomotopyEquivalence f :=
  RecoveryEquivalenceWitness.reindexRecord
    (RecoveryEquivalenceWitness.reindexRecord (carrierEquivalence a) (projection (targetData .carrier a)))
    (oldFields a σ)
noncomputable def newRecord :
    Σ f : liftedDecode (oldFields a σ ≫ sourceCode .carrier a) ⟶
      liftedDecode (oldFields a σ ≫ targetCode .carrier a), HomotopyEquivalence f :=
  RecoveryEquivalenceWitness.reindexRecord
    (RecoveryEquivalenceWitness.reindexRecord (carrierEquivalence (σ ≫ a)) (projection (targetData .carrier (σ ≫ a))))
    (newFields a σ)
theorem records_eq : oldRecord a σ = newRecord a σ := fieldRecords a σ
noncomputable def oldRecordedUa := ua (oldFields a σ ≫ sourceCode .carrier a)
  (oldFields a σ ≫ targetCode .carrier a) (oldRecord a σ).1 (oldRecord a σ).2
noncomputable def newRecordedUa := ua (oldFields a σ ≫ sourceCode .carrier a)
  (oldFields a σ ≫ targetCode .carrier a) (newRecord a σ).1 (newRecord a σ).2
theorem recordedUa_eq : oldRecordedUa a σ = newRecordedUa a σ :=
  congrArg (fun e : Σ f : liftedDecode (oldFields a σ ≫ sourceCode .carrier a) ⟶
      liftedDecode (oldFields a σ ≫ targetCode .carrier a), HomotopyEquivalence f =>
    ua (oldFields a σ ≫ sourceCode .carrier a) (oldFields a σ ≫ targetCode .carrier a) e.1 e.2)
    (records_eq a σ)
theorem oldUa_eq : oldUa a σ s = oldRecordedUa a σ :=
  (congrArg (fun p => SmallUniverse.NativeUnivalence.reindexPath p (oldFields a σ))
    (uaPath_beta .carrier a s)).trans (ua_reindex _ _ _ _ (oldFields a σ))
theorem newUa_eq : newUa a σ s = newRecordedUa a σ :=
  (congrArg (fun p => SmallUniverse.NativeUnivalence.reindexPath p (newFields a σ))
    (uaPath_beta .carrier (σ ≫ a) (Term.reindex s σ))).trans (ua_reindex _ _ _ _ (newFields a σ))
theorem uaPath_eq : oldUa a σ s = newUa a σ s :=
  (oldUa_eq a σ s).trans ((recordedUa_eq a σ).trans (newUa_eq a σ s).symm)
end SquareKit.Cubical.Cartesian.RecoveryPointedFields

namespace SquareKit.Cubical.Cartesian.RecoveryPointedFields
set_option backward.isDefEq.respectTransparency false
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence StructureIdentity.Native StructureIdentity.Native.SIP
universe u v
theorem fields_eq {Ξ : Context.{v}} {A : Family Ξ} {S : Family (total A)}
    (z₀ z₁ w₀ w₁ : Term (sigma A S))
    (p : Term (SigmaPaths.base z₀ z₁)) (q : Term (SigmaPaths.base w₀ w₁))
    (h₀ : z₀ = w₀) (h₁ : z₁ = w₁) (hp : HEq p q) :
    reindex (StructuredIdentity.StructuredPaths.fields z₀ z₁) (pair (𝟙 Ξ) p) =
    reindex (StructuredIdentity.StructuredPaths.fields w₀ w₁) (pair (𝟙 Ξ) q) := by
  subst w₀
  subst w₁
  cases eq_of_heq hp
  rfl
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
variable (s : Term (liftedDecode a))
theorem sourceObject_eq : (Term.reindex (sourceObject .carrier a s) (oldFields a σ)) =
    (Term.reindex (sourceObject .carrier (σ ≫ a) (Term.reindex s σ)) (newFields a σ)) := rfl
theorem targetObject_eq : (Term.reindex (targetObject .carrier a) (oldFields a σ)) =
    (Term.reindex (targetObject .carrier (σ ≫ a)) (newFields a σ)) := rfl
noncomputable def uaFieldsIso :
    reindex (uaFields .carrier a s) (oldFields a σ) ≅
    reindex (uaFields .carrier (σ ≫ a) (Term.reindex s σ)) (newFields a σ) := by
  let j₀ := StructuredIdentity.UaComparison.fieldsReindexIso
    (sourceObject .carrier a s) (targetObject .carrier a) (uaPath .carrier a s) (oldFields a σ)
  let j₁ := StructuredIdentity.UaComparison.fieldsReindexIso
    (sourceObject .carrier (σ ≫ a) (Term.reindex s σ)) (targetObject .carrier (σ ≫ a))
    (uaPath .carrier (σ ≫ a) (Term.reindex s σ)) (newFields a σ)
  have hp : HEq (homogeneousReindex (uaPath .carrier a s) (oldFields a σ))
      (homogeneousReindex (uaPath .carrier (σ ≫ a) (Term.reindex s σ)) (newFields a σ)) :=
    heq_of_eq (uaPath_eq a σ s)
  have h := fields_eq
    (A := SmallUniverse.family (total (reindex (targetData .carrier a) (RecoverySIPData.oldSub a σ))))
    (S := objectFields .carrier (Γ := total (reindex (targetData .carrier a) (RecoverySIPData.oldSub a σ))))
    ((Term.reindex (sourceObject .carrier a s) (oldFields a σ)))
    ((Term.reindex (targetObject .carrier a) (oldFields a σ)))
    ((Term.reindex (sourceObject .carrier (σ ≫ a) (Term.reindex s σ)) (newFields a σ)))
    ((Term.reindex (targetObject .carrier (σ ≫ a)) (newFields a σ)))
    (homogeneousReindex (uaPath .carrier a s) (oldFields a σ))
    (homogeneousReindex (uaPath .carrier (σ ≫ a) (Term.reindex s σ)) (newFields a σ))
    (sourceObject_eq a σ s) (targetObject_eq a σ) hp
  exact j₀ ≪≫ eqToIso h ≪≫ j₁.symm
end SquareKit.Cubical.Cartesian.RecoveryPointedFields

namespace SquareKit.Cubical.Cartesian.RecoveryPointedFields
set_option backward.isDefEq.respectTransparency false
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence StructureIdentity.Native StructureIdentity.Native.SIP
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
variable (s : Term (liftedDecode a))
noncomputable def mapMotive := pi (targetData .carrier a)
  (maps (preservationWitnesses .carrier a s) (uaFields .carrier a s))
noncomputable def mapMotiveIso :
    reindex (mapMotive a s) (RecoverySIPData.oldSub a σ) ≅
    reindex (mapMotive (σ ≫ a) (Term.reindex s σ)) (RecoverySIPData.newSub a σ) :=
  RecoveryPiMapsSubstitution.comparison (targetData .carrier a)
    (preservationWitnesses .carrier a s) (uaFields .carrier a s) (RecoverySIPData.oldSub a σ) ≪≫
  piSecondIso (reindex (targetData .carrier a) (RecoverySIPData.oldSub a σ))
    (functionCongr (preservationIso a σ s) (uaFieldsIso a σ s)) ≪≫
  (RecoveryPiMapsSubstitution.comparison (targetData .carrier (σ ≫ a))
    (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ))
    (uaFields .carrier (σ ≫ a) (Term.reindex s σ)) (RecoverySIPData.newSub a σ)).symm
end SquareKit.Cubical.Cartesian.RecoveryPointedFields

set_option backward.isDefEq.respectTransparency false
end
