import Examples.RestrictedGroupNerveNaturality.Cartesian.IdentityPrefix
import Examples.RestrictedGroupNerveNaturality.Cartesian.IdentityTriangle
import Examples.RestrictedGroupNerveNaturality.Cartesian.UaComparison
import Examples.RestrictedGroupNerveNaturality.Cartesian.IdentityComparison

/- ReverseRetag -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.SeedActualPrefix
open CategoryTheory
universe u
variable {Γ : Context.{u+1}} {A : Family Γ} (F : Filling A) (hF : F.Lawful)
  {x y x' y' : Term A}
theorem reverse_retag (p : Term (homogeneousPath A x y)) (hx : x = x') (hy : y = y') :
    retag (homogeneousReverse F hF p) hy hx = homogeneousReverse F hF (retag p hx hy) := by
  cases hx
  cases hy
  rfl
noncomputable def retaggedReverseComparison {B : Family Γ} (f : B ⟶ A)
    (FB : Filling B) (hFB : FB.Lawful) {v w : Term B}
    (p : Term (homogeneousPath B v w)) (q : Term (homogeneousPath A x' y'))
    (hx : Term.map f v = x') (hy : Term.map f w = y')
    (H : Term (homogeneousPath _ (retag (homogeneousPathMap f p) hx hy) q)) :
    Term (homogeneousPath _ (retag (homogeneousPathMap f (homogeneousReverse FB hFB p)) hy hx)
      (homogeneousReverse F hF q)) := by
  let K := PathMapCoherence.reverse FB hFB F hF f p
  let L := mapAndRelabel (retagMap hy hx) K
    (retagMap_apply _ hy hx)
    ((retagMap_apply _ hy hx).trans (reverse_retag F hF _ hx hy))
  exact homogeneousConcat
    (pathFilling (F.reindex (projection (interval Γ))) (hF.reindex _) _ _)
    (pathFilling_lawful (F.reindex (projection (interval Γ))) (hF.reindex _) _ _)
    L (RecoveryIdentityLoop.reverseHigher F hF _ _ H)
end SquareKit.Cubical.Cartesian.SeedActualPrefix
end

/- RightReverseEndpoints -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryUaEq
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence SeedActualPrefix
universe u
variable {Γ Δ : Context.{u+1}} (a b : Γ ⟶ smallFamilyCodes.{u})
  (e : Σ f : liftedDecode a ⟶ liftedDecode b, HomotopyEquivalence f) (σ : Δ ⟶ Γ)
attribute [local irreducible] uaMapHomotopy pathToMap pathToEquivalence HomotopyEquivalence.reindex
noncomputable def reversalFilling := equivFilling (NativeDecode.filling a) (NativeDecode.filling_lawful a)
  (NativeDecode.filling b) (NativeDecode.filling_lawful b)
theorem reversalFilling_lawful : (reversalFilling a b).Lawful :=
  equivFilling_lawful _ (NativeDecode.filling_lawful a) _ (NativeDecode.filling_lawful b)
noncomputable def reversedFresh := homogeneousReverse (reversalFilling a b) (reversalFilling_lawful a b) (fresh a b e)
theorem startEndpoint :
  Term.map (equivReindexIso (liftedDecode a) (liftedDecode b) σ).hom
    (Term.reindex (equivSections _ _ ⟨e.1,e.2⟩) σ) =
  equivSections (liftedDecode (σ ≫ a)) (liftedDecode (σ ≫ b))
    ⟨(RecoveryEquivalenceWitness.reindexRecord e σ).1, (RecoveryEquivalenceWitness.reindexRecord e σ).2⟩ := SeedEquivalencePaths.equivEndpoint_reindex σ e.1 e.2
theorem finishEndpoint :
  Term.map (equivReindexIso (liftedDecode a) (liftedDecode b) σ).hom
    (Term.reindex (equivSections _ _ ⟨(finish a b e).1,(finish a b e).2⟩) σ) =
  equivSections (liftedDecode (σ ≫ a)) (liftedDecode (σ ≫ b))
    ⟨(finish (σ ≫ a) (σ ≫ b) (RecoveryEquivalenceWitness.reindexRecord e σ)).1,
     (finish (σ ≫ a) (σ ≫ b) (RecoveryEquivalenceWitness.reindexRecord e σ)).2⟩ := (startEndpoint a b (finish a b e) σ).trans
  (congrArg (fun r : Σ f : liftedDecode (σ ≫ a) ⟶ liftedDecode (σ ≫ b), HomotopyEquivalence f => equivSections _ _ ⟨r.1,r.2⟩) (finish_reindex a b e σ))
noncomputable def rawRestricted : Term (homogeneousPath (equiv (liftedDecode (σ ≫ a)) (liftedDecode (σ ≫ b)))
  (equivSections _ _ ⟨(RecoveryEquivalenceWitness.reindexRecord e σ).1, (RecoveryEquivalenceWitness.reindexRecord e σ).2⟩)
  (equivSections _ _ ⟨(finish (σ ≫ a) (σ ≫ b) (RecoveryEquivalenceWitness.reindexRecord e σ)).1, (finish (σ ≫ a) (σ ≫ b) (RecoveryEquivalenceWitness.reindexRecord e σ)).2⟩)) := retag
  (homogeneousPathMap (equivReindexIso (liftedDecode a) (liftedDecode b) σ).hom (homogeneousReindex (fresh a b e) σ))
  (startEndpoint a b e σ) (finishEndpoint a b e σ)
theorem rawRestricted_eq : rawRestricted a b e σ = restricted a b e σ := by
  apply pathApp_injective
  rfl
noncomputable def reversedRestricted : Term (homogeneousPath (equiv (liftedDecode (σ ≫ a)) (liftedDecode (σ ≫ b)))
  (equivSections _ _ ⟨(finish (σ ≫ a) (σ ≫ b) (RecoveryEquivalenceWitness.reindexRecord e σ)).1, (finish (σ ≫ a) (σ ≫ b) (RecoveryEquivalenceWitness.reindexRecord e σ)).2⟩)
  (equivSections _ _ ⟨(RecoveryEquivalenceWitness.reindexRecord e σ).1, (RecoveryEquivalenceWitness.reindexRecord e σ).2⟩)) := retag
  (homogeneousPathMap (equivReindexIso (liftedDecode a) (liftedDecode b) σ).hom (homogeneousReindex (reversedFresh a b e) σ))
  (finishEndpoint a b e σ) (startEndpoint a b e σ)
attribute [local irreducible] fresh restricted rawRestricted reversedFresh homogeneousReverse

end SquareKit.Cubical.Cartesian.RecoveryUaEq
end

/- RightReverseRaw -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryUaEq
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence SeedActualPrefix
universe u
variable {Γ Δ : Context.{u+1}} (a b : Γ ⟶ smallFamilyCodes.{u})
  (e : Σ f : liftedDecode a ⟶ liftedDecode b, HomotopyEquivalence f) (σ : Δ ⟶ Γ)
attribute [local irreducible] uaMapHomotopy pathToMap pathToEquivalence HomotopyEquivalence.reindex
attribute [local irreducible] fresh restricted rawRestricted reversedFresh homogeneousReverse
noncomputable def rawCoherence := retag (coherence a b e σ) (rawRestricted_eq a b e σ).symm rfl

end SquareKit.Cubical.Cartesian.RecoveryUaEq
end

/- RightReverseCore -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryUaEq
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence SeedActualPrefix
universe u
variable {Γ Δ : Context.{u+1}} (a b : Γ ⟶ smallFamilyCodes.{u})
  (e : Σ f : liftedDecode a ⟶ liftedDecode b, HomotopyEquivalence f) (σ : Δ ⟶ Γ)
attribute [local irreducible] uaMapHomotopy pathToMap pathToEquivalence HomotopyEquivalence.reindex
attribute [local irreducible] fresh restricted rawRestricted reversedFresh homogeneousReverse
attribute [local semireducible] rawRestricted
noncomputable def reverseCore :=
  retaggedReverseComparison (reversalFilling (σ ≫ a) (σ ≫ b)) (reversalFilling_lawful (σ ≫ a) (σ ≫ b))
    (equivReindexIso (liftedDecode a) (liftedDecode b) σ).hom
    ((reversalFilling a b).reindex σ) ((reversalFilling_lawful a b).reindex σ)
    (homogeneousReindex (fresh a b e) σ)
    (fresh (σ ≫ a) (σ ≫ b) (RecoveryEquivalenceWitness.reindexRecord e σ))
    (startEndpoint a b e σ) (finishEndpoint a b e σ) (rawCoherence a b e σ)

end SquareKit.Cubical.Cartesian.RecoveryUaEq
end

/- RightUaEqReverse -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryUaEq
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence SeedActualPrefix
universe u
variable {Γ Δ : Context.{u+1}} (a b : Γ ⟶ smallFamilyCodes.{u})
  (e : Σ f : liftedDecode a ⟶ liftedDecode b, HomotopyEquivalence f) (σ : Δ ⟶ Γ)
attribute [local irreducible] uaMapHomotopy pathToMap pathToEquivalence HomotopyEquivalence.reindex
attribute [local irreducible] fresh restricted rawRestricted reversedFresh homogeneousReverse
theorem reverseTransport : reversedRestricted a b e σ =
    retag (homogeneousPathMap (equivReindexIso (liftedDecode a) (liftedDecode b) σ).hom
      (homogeneousReverse ((reversalFilling a b).reindex σ) ((reversalFilling_lawful a b).reindex σ)
        (homogeneousReindex (fresh a b e) σ)))
      (finishEndpoint a b e σ) (startEndpoint a b e σ) := by
  unfold reversedRestricted reversedFresh
  exact congrArg (fun h => retag
    (homogeneousPathMap (equivReindexIso (liftedDecode a) (liftedDecode b) σ).hom h)
    (finishEndpoint a b e σ) (startEndpoint a b e σ))
    (StructureIdentity.Coherence.reverse_reindex (reversalFilling a b) (reversalFilling_lawful a b) (fresh a b e) σ)
attribute [local semireducible] reversedFresh
noncomputable def reversedCoherence : Term (homogeneousPath _ (reversedRestricted a b e σ)
    (reversedFresh (σ ≫ a) (σ ≫ b) (RecoveryEquivalenceWitness.reindexRecord e σ))) :=
  retag (reverseCore a b e σ) (reverseTransport a b e σ).symm rfl
end SquareKit.Cubical.Cartesian.RecoveryUaEq
end

/- RightInverseProbe -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryRightInverse
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
universe u
variable {Γ Δ : Context.{u+1}} (a b : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
  (s : Term (reindex (equivalences a b) σ))
noncomputable def decoded := (equivReindexSections (liftedDecode a) (liftedDecode b) σ).symm s
noncomputable def compared := uaEquivalenceComparison (σ ≫ a) (σ ≫ b) (decoded a b σ s).1 (decoded a b σ s).2
attribute [local irreducible] uaEquivalenceComparison
 theorem body : pathApp (rightInverseAt a b σ s) =
    pathApp (homogeneousPathMap (equivReindexIso (liftedDecode a) (liftedDecode b) σ).inv
      (homogeneousReverse (equivFilling (NativeDecode.filling (σ ≫ a)) (NativeDecode.filling_lawful _) (NativeDecode.filling (σ ≫ b)) (NativeDecode.filling_lawful _)) (equivFilling_lawful _ (NativeDecode.filling_lawful _) _ (NativeDecode.filling_lawful _)) (compared a b σ s))) := by
  unfold rightInverseAt
  rw [pathApp_lam]
  unfold encodedRoundtripAt
  rw [pathApp_lam]
  rfl
end SquareKit.Cubical.Cartesian.RecoveryRightInverse
end

/- RightMappedProbe -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryRightInverse
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
universe u
 theorem map_body {Ω : Context.{u}} {A B : Family Ω} (f : A ⟶ B)
    {x y : Term A} (p : Term (homogeneousPath A x y)) :
    pathApp (homogeneousPathMap f p) = Term.map (Functor.whiskerLeft (projection (interval Ω)).mapElements f) (pathApp p) := by
  apply Term.ext
  intro z
  rfl
variable {Γ Δ : Context.{u+1}} (a b : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
  (s : Term (reindex (equivalences a b) σ))
attribute [local irreducible] rightInverseAt compared uaEquivalenceComparison
 theorem mapped_body :
    pathApp (homogeneousPathMap (equivReindexIso (liftedDecode a) (liftedDecode b) σ).hom
      (rightInverseAt a b σ s)) =
    pathApp (homogeneousReverse (equivFilling (NativeDecode.filling (σ ≫ a)) (NativeDecode.filling_lawful _) (NativeDecode.filling (σ ≫ b)) (NativeDecode.filling_lawful _)) (equivFilling_lawful _ (NativeDecode.filling_lawful _) _ (NativeDecode.filling_lawful _)) (compared a b σ s)) := by
  rw [map_body, body, map_body]
  exact Term.map_iso_roundtrip
    (Functor.isoWhiskerLeft (projection (interval Δ)).mapElements
      (equivReindexIso (liftedDecode a) (liftedDecode b) σ)).symm _
end SquareKit.Cubical.Cartesian.RecoveryRightInverse
end

/- RightRecordsProbe -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryRightInverse
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
universe u
variable {Γ Δ Θ : Context.{u+1}} (a b : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
  (s : Term (reindex (equivalences a b) σ)) (τ : Θ ⟶ Δ)
theorem decoded_reindex : RecoveryEquivalenceWitness.reindexRecord (decoded a b σ s) τ =
    decoded a b (τ ≫ σ) (Term.reindex s τ) :=
  (StructureIdentity.Native.equivReindexSections_symm_reindex (liftedDecode a) (liftedDecode b) σ τ s).symm
theorem decoded_mapped : decoded (σ ≫ a) (σ ≫ b) (𝟙 Δ)
    (Term.map (equivReindexIso (liftedDecode a) (liftedDecode b) σ).hom s) = decoded a b σ s := by
  have h := equivReindexIso_hom_sections (liftedDecode a) (liftedDecode b) σ s
  let C := liftedDecode (σ ≫ a)
  let D := liftedDecode (σ ≫ b)
  let d := decoded a b σ s
  apply (equivReindexSections C D (𝟙 Δ)).injective
  exact (Equiv.apply_symm_apply _ _).trans
    (h.trans (equivReindexSections_id C D d.1 d.2).symm)
end SquareKit.Cubical.Cartesian.RecoveryRightInverse
namespace SquareKit.Cubical.Cartesian.RecoveryEquivIsoComposition
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ Δ Θ Ω : Context.{u}} (A B : Family Γ) (σ : Δ ⟶ Γ) (τ : Θ ⟶ Δ) (ρ : Ω ⟶ Θ)
theorem sections (s : Term (reindex (equiv A B) (ρ ≫ τ ≫ σ))) :
    Term.map (Functor.whiskerLeft ρ.mapElements (equivReindexIso (reindex A σ) (reindex B σ) τ).hom)
      (Term.map (Functor.whiskerLeft (ρ ≫ τ).mapElements (equivReindexIso A B σ).hom) s) =
    Term.map (Functor.whiskerLeft ρ.mapElements (equivReindexIso A B (τ ≫ σ)).hom) s := by
  simp only [equivReindexIso_hom_reindex_sections, Equiv.symm_apply_apply]
  rfl
theorem hom_comp :
    Functor.whiskerLeft τ.mapElements (equivReindexIso A B σ).hom ≫
      (equivReindexIso (reindex A σ) (reindex B σ) τ).hom = (equivReindexIso A B (τ ≫ σ)).hom := by
  apply NatTrans.ext
  funext x
  apply ConcreteCategory.hom_ext
  intro z
  let C := reindex (equiv A B) (τ ≫ σ)
  exact congrArg (fun t => t.val (extendObj C x z)) (sections A B σ τ (projection C) (generic C))
theorem identity_sections (s : Term (equiv A B)) : Term.map (equivReindexIso A B (𝟙 Γ)).hom s = s := by
  let d := (equivReindexSections A B (𝟙 Γ)).symm s
  have h := equivReindexIso_hom_sections A B (𝟙 Γ) s
  exact h.trans ((equivReindexSections_id A B d.1 d.2).symm.trans (Equiv.apply_symm_apply _ _))
theorem hom_id : (equivReindexIso A B (𝟙 Γ)).hom = 𝟙 _ := by
  apply NatTrans.ext
  funext x
  apply ConcreteCategory.hom_ext
  intro z
  let C := equiv A B
  have h := equivReindexIso_hom_reindex_sections A B (𝟙 Γ) (projection C) (generic C)
  have hi : equivReindexSections A B (projection C) ((equivReindexSections A B (projection C)).symm (generic C)) = generic C :=
    Equiv.apply_symm_apply _ _
  exact congrArg (fun t => t.val (extendObj C x z)) (h.trans hi)
end SquareKit.Cubical.Cartesian.RecoveryEquivIsoComposition
end

/- ActualUaEqFresh -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryUaEq
open CategoryTheory SmallUniverse SmallUniverse.NativeUnivalence
universe u
variable {Γ : Context.{u+1}} (a b : Γ ⟶ smallFamilyCodes.{u})
  (e : Σ f : liftedDecode a ⟶ liftedDecode b, HomotopyEquivalence f)
attribute [local irreducible] EquivalencePaths.ofHomotopy uaMapHomotopy pathToMap pathToEquivalence
theorem actual_fresh_body : pathApp (uaEquivalenceComparison a b e.1 e.2) = pathApp (fresh a b e) := by
  unfold uaEquivalenceComparison fresh finish pathRecord
  rfl
end SquareKit.Cubical.Cartesian.RecoveryUaEq
end

/- ReverseBodyCongr -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A : Family Γ} (F : Filling A) (hF : F.Lawful)
  {x y x' y' : Term A} (p : Term (homogeneousPath A x y)) (q : Term (homogeneousPath A x' y'))
theorem reverse_body_congr (h : pathApp p = pathApp q) :
    pathApp (homogeneousReverse F hF p) = pathApp (homogeneousReverse F hF q) := by
  have hx : x = x' := (pathApp_zero p).symm.trans
    ((congrArg (fun t => Term.reindex t (endpointSub Γ false)) h).trans (pathApp_zero q))
  have hy : y = y' := (pathApp_one p).symm.trans
    ((congrArg (fun t => Term.reindex t (endpointSub Γ true)) h).trans (pathApp_one q))
  cases hx
  cases hy
  have hp : p = q := pathApp_injective h
  cases hp
  rfl
end SquareKit.Cubical.Cartesian
end

/- RightReindexBodies -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryRightInverse
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence SeedActualPrefix
universe u
variable {Γ Δ Θ : Context.{u+1}} (a b : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
  (s : Term (reindex (equivalences a b) σ)) (τ : Θ ⟶ Δ)
attribute [local irreducible] rightInverseAt compared uaEquivalenceComparison RecoveryUaEq.fresh
attribute [local semireducible] compared
theorem canonical_body :
    pathApp (homogeneousPathMap (equivReindexIso (liftedDecode a) (liftedDecode b) σ).hom
      (rightInverseAt a b σ s)) =
    pathApp (RecoveryUaEq.reversedFresh (σ ≫ a) (σ ≫ b) (decoded a b σ s)) := by
  exact (mapped_body a b σ s).trans
    (reverse_body_congr (RecoveryUaEq.reversalFilling (σ ≫ a) (σ ≫ b))
      (RecoveryUaEq.reversalFilling_lawful (σ ≫ a) (σ ≫ b)) _ _
      (RecoveryUaEq.actual_fresh_body (σ ≫ a) (σ ≫ b) (decoded a b σ s)))
theorem nested_body :
    pathApp (homogeneousPathMap (equivReindexIso (liftedDecode (σ ≫ a)) (liftedDecode (σ ≫ b)) τ).hom
      (homogeneousReindex (homogeneousPathMap (equivReindexIso (liftedDecode a) (liftedDecode b) σ).hom
        (rightInverseAt a b σ s)) τ)) =
    pathApp (RecoveryUaEq.reversedRestricted (σ ≫ a) (σ ≫ b) (decoded a b σ s) τ) := by
  unfold RecoveryUaEq.reversedRestricted
  simp only [retag, pathApp_lam]
  exact reindexMapBody τ (equivReindexIso (liftedDecode (σ ≫ a)) (liftedDecode (σ ≫ b)) τ).hom
    (homogeneousPathMap (equivReindexIso (liftedDecode a) (liftedDecode b) σ).hom
      (rightInverseAt a b σ s))
    (RecoveryUaEq.reversedFresh (σ ≫ a) (σ ≫ b) (decoded a b σ s))
    (canonical_body a b σ s)
theorem nested_composite_body :
    pathApp (homogeneousPathMap (equivReindexIso (liftedDecode (σ ≫ a)) (liftedDecode (σ ≫ b)) τ).hom
      (homogeneousReindex (homogeneousPathMap (equivReindexIso (liftedDecode a) (liftedDecode b) σ).hom
        (rightInverseAt a b σ s)) τ)) =
    pathApp (homogeneousPathMap (equivReindexIso (liftedDecode a) (liftedDecode b) (τ ≫ σ)).hom
      (homogeneousReindex (rightInverseAt a b σ s) τ)) :=
  reindexSquare_body τ _ _ _ (𝟙 _)
    ((RecoveryEquivIsoComposition.hom_comp (liftedDecode a) (liftedDecode b) σ τ).trans
      (Category.comp_id _).symm) (rightInverseAt a b σ s)
theorem reindexed_body :
    pathApp (homogeneousPathMap (equivReindexIso (liftedDecode a) (liftedDecode b) (τ ≫ σ)).hom
      (homogeneousReindex (rightInverseAt a b σ s) τ)) =
    pathApp (RecoveryUaEq.reversedRestricted (σ ≫ a) (σ ≫ b) (decoded a b σ s) τ) :=
  (nested_composite_body a b σ s τ).symm.trans (nested_body a b σ s τ)
end SquareKit.Cubical.Cartesian.RecoveryRightInverse
end

/- RightPresentation -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryRightPresentation
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence RecoveryRightInverse
universe u
theorem mapped_identity_body {Γ : Context.{u}} (A B : Family Γ)
    {x y : Term (equiv A B)} (p : Term (homogeneousPath (equiv A B) x y)) :
    pathApp (homogeneousPathMap (equivReindexIso A B (𝟙 Γ)).hom p) = pathApp p := by
  rw [map_body, RecoveryEquivIsoComposition.hom_id]
  rfl
variable {Γ Δ : Context.{u+1}} (a b : Γ ⟶ smallFamilyCodes.{u})
attribute [local irreducible] rightInverseAt RecoveryUaEq.reversedFresh
theorem identity_body (s : Term (equivalences a b)) :
    pathApp (rightInverseAt a b (𝟙 Γ) s) =
      pathApp (RecoveryUaEq.reversedFresh a b (decoded a b (𝟙 Γ) s)) :=
  (mapped_identity_body (liftedDecode a) (liftedDecode b) (rightInverseAt a b (𝟙 Γ) s)).symm.trans
    (canonical_body a b (𝟙 Γ) s)
variable (σ : Δ ⟶ Γ) (s : Term (reindex (equivalences a b) σ))
theorem bodies :
    pathApp (homogeneousPathMap (equivReindexIso (liftedDecode a) (liftedDecode b) σ).hom
      (rightInverseAt a b σ s)) =
    pathApp (rightInverseAt (σ ≫ a) (σ ≫ b) (𝟙 Δ)
      (Term.map (equivReindexIso (liftedDecode a) (liftedDecode b) σ).hom s)) := by
  rw [canonical_body, identity_body]
  exact congrArg (fun e => pathApp (RecoveryUaEq.reversedFresh (σ ≫ a) (σ ≫ b) e)) (decoded_mapped a b σ s).symm
end SquareKit.Cubical.Cartesian.RecoveryRightPresentation
end

/- HigherFromBodies -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryHigherBodies
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A : Family Γ} {x y x' y' : Term A}
noncomputable def comparison
    (p q : Term (homogeneousPath A x y))
    (p' q' : Term (homogeneousPath A x' y'))
    (H : Term (homogeneousPath _ p' q'))
    (hp : pathApp p = pathApp p') (hq : pathApp q = pathApp q') :
    Term (homogeneousPath _ p q) := by
  have hx : x = x' := (pathApp_zero p).symm.trans
    ((congrArg (fun t => Term.reindex t (endpointSub Γ false)) hp).trans (pathApp_zero p'))
  have hy : y = y' := (pathApp_one p).symm.trans
    ((congrArg (fun t => Term.reindex t (endpointSub Γ true)) hp).trans (pathApp_one p'))
  cases hx
  cases hy
  have ep : p = p' := pathApp_injective hp
  have eq : q = q' := pathApp_injective hq
  cases ep
  cases eq
  exact H
end SquareKit.Cubical.Cartesian.RecoveryHigherBodies
end

/- RightReindexComparison -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryRightInverse
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence SeedActualPrefix
universe u
variable {Γ Δ Θ : Context.{u+1}} (a b : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
  (s : Term (reindex (equivalences a b) σ)) (τ : Θ ⟶ Δ)
noncomputable def canonicalReverseBody
    {Ξ : Context.{u+1}} (c d : Ξ ⟶ smallFamilyCodes.{u})
    (e : Σ f : liftedDecode c ⟶ liftedDecode d, HomotopyEquivalence f) :=
  pathApp (RecoveryUaEq.reversedFresh c d e)
attribute [local irreducible] rightInverseAt RecoveryUaEq.fresh RecoveryUaEq.restricted RecoveryUaEq.reversedCoherence
 theorem fresh_reindexed_body :
    pathApp (homogeneousPathMap (equivReindexIso (liftedDecode a) (liftedDecode b) (τ ≫ σ)).hom
      (rightInverseAt a b (τ ≫ σ) (Term.reindex s τ))) =
    pathApp (RecoveryUaEq.reversedFresh (τ ≫ σ ≫ a) (τ ≫ σ ≫ b)
        (RecoveryEquivalenceWitness.reindexRecord (decoded a b σ s) τ)) :=
  (canonical_body a b (τ ≫ σ) (Term.reindex s τ)).trans
    (congrArg (canonicalReverseBody (τ ≫ σ ≫ a) (τ ≫ σ ≫ b)) (decoded_reindex a b σ s τ).symm)
noncomputable def reindexComparison :=
  RecoveryHigherBodies.comparison
    (homogeneousPathMap (equivReindexIso (liftedDecode a) (liftedDecode b) (τ ≫ σ)).hom
      (homogeneousReindex (rightInverseAt a b σ s) τ))
    (homogeneousPathMap (equivReindexIso (liftedDecode a) (liftedDecode b) (τ ≫ σ)).hom
      (rightInverseAt a b (τ ≫ σ) (Term.reindex s τ)))
    _ _ (RecoveryUaEq.reversedCoherence (σ ≫ a) (σ ≫ b) (decoded a b σ s) τ)
    (reindexed_body a b σ s τ) (fresh_reindexed_body a b σ s τ)
end SquareKit.Cubical.Cartesian.RecoveryRightInverse
end

/- KAssembly -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySuffixK
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence SeedActualPrefix
open RecoveryChosenTriangle RecoverySuffixConditional RecoveryChosenTriangleTransport
universe u
theorem evaluation_iso {Γ Δ : Context.{u+1}} (A B : Family Γ) (σ : Δ ⟶ Γ)
    (t : Term (equiv A B)) :
    Term.map (equivReindexIso A B ((σ ≫ pair (A := equiv A B) (𝟙 Γ) t) ≫ projection (equiv A B))).hom
      (Term.reindex (generic (equiv A B)) (σ ≫ pair (A := equiv A B) (𝟙 Γ) t)) =
    Term.map (equivReindexIso A B σ).hom (Term.reindex t σ) := rfl

theorem square_section {Γ Δ : Context.{u+1}} {A B : Family Γ} {C D : Family Δ}
    (σ : Δ ⟶ Γ) (f : A ⟶ B) (i : reindex A σ ⟶ C) (j : reindex B σ ⟶ D) (k : C ⟶ D)
    (square : Functor.whiskerLeft σ.mapElements f ≫ j = i ≫ k) (p : Term A) :
    Term.map j (Term.reindex (Term.map f p) σ) = Term.map k (Term.map i (Term.reindex p σ)) :=
  congrArg (fun m => Term.map m (Term.reindex p σ)) square

def unwhiskerIdentity {Γ : Context.{u+1}} {A B : Family Γ} (f : A ⟶ B) (g : B ⟶ A)
    (s : Term B)
    (p : Term (homogeneousPath (reindex B (𝟙 Γ))
      (Term.map (Functor.whiskerLeft (𝟙 Γ : Γ ⟶ Γ).mapElements f)
        (Term.map (Functor.whiskerLeft (𝟙 Γ : Γ ⟶ Γ).mapElements g) s)) s)) :
    Term (homogeneousPath B (Term.map f (Term.map g s)) s) := p

noncomputable def joinHigher {Ω : Context.{u+1}} {B : Family Ω}
    (F : Filling B) (hF : F.Lawful) {x y : Term B}
    (p q r s : Term (homogeneousPath B x y))
    (S : Term (homogeneousPath _ p q)) (T : Term (homogeneousPath _ s r)) (e : q = r) :
    Term (homogeneousPath _ p s) :=
  homogeneousConcat
    (pathFilling (F.reindex (projection (interval Ω))) (hF.reindex _) x y)
    (pathFilling_lawful (F.reindex (projection (interval Ω))) (hF.reindex _) x y)
    S (retag (homogeneousReverse (pathFilling (F.reindex (projection (interval Ω))) (hF.reindex _) x y)
      (pathFilling_lawful (F.reindex (projection (interval Ω))) (hF.reindex _) x y) T) e.symm rfl)

def rightAtHigherTyped {Ω : Context.{u+1}} {A B : Family Ω} (f : A ⟶ B) (g : B ⟶ A)
    (h : Term (homogeneousPath (reindex B (projection B))
      (Term.map (Functor.whiskerLeft (projection B).mapElements f)
        (Term.map (Functor.whiskerLeft (projection B).mapElements g) (generic B))) (generic B)))
    (x : Term A)
    (q : Term (homogeneousPath B (Term.map f (Term.map g (Term.map f x))) (Term.map f x)))
    (H : Term (homogeneousPath _ (rightAt g h x) q)) :
    Term (homogeneousPath (homogeneousPath B (Term.map f (Term.map g (Term.map f x))) (Term.map f x))
      (rightAt g h x) q) := H

variable {Γ Δ : Context.{u+1}} (a b : Γ ⟶ smallFamilyCodes.{u})
  (σ : Δ ⟶ Γ) (p : Term (paths a b))

noncomputable def evaluation : Γ ⟶ total (equivalences a b) := pair (𝟙 Γ) (Term.map (pathToEquiv a b) p)
noncomputable def midpoint :
    Term (homogeneousPath (equivalences (σ ≫ a) (σ ≫ b))
      (Term.map (pathToEquiv (σ ≫ a) (σ ≫ b)) (roundtrip (σ ≫ a) (σ ≫ b) (reindexPath p σ)))
      (Term.map (pathToEquiv (σ ≫ a) (σ ≫ b)) (reindexPath p σ))) :=
  unwhiskerIdentity (pathToEquiv (σ ≫ a) (σ ≫ b)) (equivToPath (σ ≫ a) (σ ≫ b))
    (Term.map (pathToEquiv (σ ≫ a) (σ ≫ b)) (reindexPath p σ))
    (rightInverseAt (σ ≫ a) (σ ≫ b) (𝟙 Δ)
      (Term.map (pathToEquiv (σ ≫ a) (σ ≫ b)) (reindexPath p σ)))
noncomputable def sourceLeft :=
  homogeneousPathMap
    (equivReindexIso (liftedDecode a) (liftedDecode b)
      ((σ ≫ evaluation a b p) ≫ projection (equivalences a b))).hom
    (homogeneousReindex (rightInverseAt a b (projection (equivalences a b)) (generic (equivalences a b)))
      (σ ≫ evaluation a b p))
noncomputable def sourceRight :=
  homogeneousPathMap
    (equivReindexIso (liftedDecode a) (liftedDecode b)
      ((σ ≫ evaluation a b p) ≫ projection (equivalences a b))).hom
    (rightInverseAt a b ((σ ≫ evaluation a b p) ≫ projection (equivalences a b))
      (Term.reindex (generic (equivalences a b)) (σ ≫ evaluation a b p)))
noncomputable def sourceComparison : Term (homogeneousPath _ (sourceLeft a b σ p) (sourceRight a b σ p)) :=
  RecoveryRightInverse.reindexComparison a b (projection (equivalences a b))
    (generic (equivalences a b)) (σ ≫ evaluation a b p)

attribute [local irreducible] rightInverseAt rightInverseHomotopy sourceLeft sourceRight midpoint
attribute [local irreducible] pathToEquiv equivToPath equivReindexIso

theorem homogeneousReindex_comp {Ω Ξ Ζ : Context.{u+1}} {A : Family Ω} {x y : Term A}
    (q : Term (homogeneousPath A x y)) (ρ : Ξ ⟶ Ω) (τ : Ζ ⟶ Ξ) :
    homogeneousReindex (homogeneousReindex q ρ) τ = homogeneousReindex q (τ ≫ ρ) := by
  apply pathApp_injective
  rfl

theorem source_left_body : pathApp (restrictedRight a b σ p) = pathApp (sourceLeft a b σ p) := by
  unfold restrictedRight transportedRight retag
  rw [pathApp_lam]
  unfold rightAt sourceLeft rightInverseHomotopy evaluation
  rw [homogeneousReindex_comp]
  rfl

theorem section_eq :
    Term.map (equivReindexIso (liftedDecode a) (liftedDecode b)
      ((σ ≫ evaluation a b p) ≫ projection (equivalences a b))).hom
      (Term.reindex (generic (equivalences a b)) (σ ≫ evaluation a b p)) =
    Term.map (pathToEquiv (σ ≫ a) (σ ≫ b)) (reindexPath p σ) :=
  (evaluation_iso (liftedDecode a) (liftedDecode b) σ (Term.map (pathToEquiv a b) p)).trans
    (square_section σ (pathToEquiv a b)
      (pathReindexIso (reindex (family Γ) (projection (interval Γ))) (term a) (term b) σ).hom
      (equivReindexIso (liftedDecode a) (liftedDecode b) σ).hom
      (pathToEquiv (σ ≫ a) (σ ≫ b)) (decodeMap_square a b σ) p)

theorem source_right_body : pathApp (sourceRight a b σ p) = pathApp (midpoint a b σ p) := by
  unfold sourceRight midpoint unwhiskerIdentity
  simp only [evaluation]
  rw [RecoveryRightPresentation.bodies]
  exact congrArg (fun s => pathApp (rightInverseAt (σ ≫ a) (σ ≫ b) (𝟙 Δ) s)) (section_eq a b σ p)

noncomputable def sourceToMidpoint : Term (homogeneousPath _ (restrictedRight a b σ p) (midpoint a b σ p)) :=
  RecoveryHigherBodies.comparison (restrictedRight a b σ p) (midpoint a b σ p)
    (sourceLeft a b σ p) (sourceRight a b σ p) (sourceComparison a b σ p)
    (source_left_body a b σ p) (source_right_body a b σ p).symm
theorem whiskeredIdentity_section {Ω Ξ : Context.{u+1}} {A : Family Ω} (ρ : Ξ ⟶ Ω)
    (t : Term (reindex A ρ)) : Term.map (Functor.whiskerLeft ρ.mapElements (𝟙 A)) t = t := by
  apply Term.ext
  intro z
  rfl

theorem reindex_identity_body {Ω : Context.{u+1}} {A : Family Ω} {x y : Term A}
    (q : Term (homogeneousPath A x y)) : pathApp (homogeneousReindex q (𝟙 Ω)) = pathApp q := rfl

theorem right_identity_body : pathApp (restrictedRight a b (𝟙 Γ) p) =
    pathApp (rightAt (equivToPath a b) (rightInverseHomotopy a b) p) := by
  unfold restrictedRight transportedRight retag
  rw [pathApp_lam]
  exact (RecoveryRightPresentation.mapped_identity_body (liftedDecode a) (liftedDecode b)
    (homogeneousReindex (rightAt (equivToPath a b) (rightInverseHomotopy a b) p) (𝟙 Γ))).trans
      (reindex_identity_body _)

noncomputable def canonical :=
  unwhiskerIdentity (pathToEquiv a b) (equivToPath a b) (Term.map (pathToEquiv a b) p)
    (rightInverseAt a b (𝟙 Γ) (Term.map (pathToEquiv a b) p))

theorem canonical_midpoint_body : pathApp (canonical a b p) = pathApp (midpoint a b (𝟙 Γ) p) := by
  unfold canonical midpoint
  rfl

theorem midpoint_canonical : midpoint a b σ p = canonical (σ ≫ a) (σ ≫ b) (reindexPath p σ) := by
  unfold midpoint canonical
  rfl

noncomputable def targetToCanonical :
    Term (homogeneousPath _ (rightAt (equivToPath a b) (rightInverseHomotopy a b) p) (canonical a b p)) :=
  RecoveryHigherBodies.comparison _ _
    (restrictedRight a b (𝟙 Γ) p) (midpoint a b (𝟙 Γ) p) (sourceToMidpoint a b (𝟙 Γ) p)
    (right_identity_body a b p).symm (canonical_midpoint_body a b p)

noncomputable def targetTyped :=
  rightAtHigherTyped (pathToEquiv a b) (equivToPath a b) (rightInverseHomotopy a b) p
    (canonical a b p) (targetToCanonical a b p)

noncomputable def joinCore :=
  joinHigher (x := Term.map (pathToEquiv (σ ≫ a) (σ ≫ b))
      (roundtrip (σ ≫ a) (σ ≫ b) (reindexPath p σ)))
    (y := Term.map (pathToEquiv (σ ≫ a) (σ ≫ b)) (reindexPath p σ))
    (equivalencesFilling (σ ≫ a) (σ ≫ b)) (equivalencesFilling_lawful (σ ≫ a) (σ ≫ b))

attribute [local semireducible] pathToEquiv equivToPath equivReindexIso
noncomputable def coherence :=
  joinCore a b σ p
    (restrictedRight a b σ p) (midpoint a b σ p)
    (canonical (σ ≫ a) (σ ≫ b) (reindexPath p σ))
    (rightAt (equivToPath (σ ≫ a) (σ ≫ b)) (rightInverseHomotopy (σ ≫ a) (σ ≫ b)) (reindexPath p σ))
    (sourceToMidpoint a b σ p) (targetTyped (σ ≫ a) (σ ≫ b) (reindexPath p σ))
    (midpoint_canonical a b σ p)

noncomputable def suffix : Term (homogeneousPath _ (SeedActualIdentity.alignedSuffix a σ)
    (leftInverseAt (σ ≫ a) (σ ≫ a) (homogeneousRefl (term (σ ≫ a))))) :=
  RecoverySuffixConditional.identitySuffix a σ (coherence a a σ (homogeneousRefl (term a)))
end SquareKit.Cubical.Cartesian.RecoverySuffixK
end
