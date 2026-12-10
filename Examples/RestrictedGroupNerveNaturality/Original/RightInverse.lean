import SquareKit.Internal.Cubical.StructureMapNaturality.Substitution
import Examples.RestrictedGroupNerveNaturality.Original.EquivalencePaths
import Examples.RestrictedGroupNerveNaturality.Original.EquivalenceReindex
import Examples.RestrictedGroupNerveNaturality.Original.HigherPaths
import Examples.RestrictedGroupNerveNaturality.Original.IdentityPrefix
import Examples.RestrictedGroupNerveNaturality.Original.Unglue

section RightUaEqRecords
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryUaEq
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence SeedActualPrefix
universe u
variable {Γ Δ : Context.{u+1}} (a b : Γ ⟶ smallFamilyCodes.{u})
  (e : Σ f : liftedDecode a ⟶ liftedDecode b, HomotopyEquivalence f) (σ : Δ ⟶ Γ)
noncomputable def pathRecord {Ξ : Context.{u+1}} {a b : Ξ ⟶ smallFamilyCodes.{u}} (p : Term (paths a b)) :
    Σ f : liftedDecode a ⟶ liftedDecode b, HomotopyEquivalence f := ⟨pathToMap p, pathToEquivalence p⟩
noncomputable def finish := pathRecord (ua a b e.1 e.2)
theorem finish_reindex : RecoveryEquivalenceWitness.reindexRecord (finish a b e) σ =
    finish (σ ≫ a) (σ ≫ b) (RecoveryEquivalenceWitness.reindexRecord e σ) := by
  have h : RecoveryEquivalenceWitness.reindexRecord (finish a b e) σ = pathRecord (reindexPath (ua a b e.1 e.2) σ) :=
    Sigma.ext (pathToMap_reindex (ua a b e.1 e.2) σ) (pathToEquivalence_reindex (ua a b e.1 e.2) σ)
  exact h.trans (congrArg pathRecord (ua_reindex a b e.1 e.2 σ))
attribute [local irreducible] EquivalencePaths.ofHomotopy SeedEquivalencePaths.rebuiltOfHomotopy uaMapHomotopy pathToMap pathToEquivalence HomotopyEquivalence.reindex
noncomputable def fresh := EquivalencePaths.ofHomotopy e.1 (finish a b e).1
  (uaMapHomotopy a b e.1 e.2) (NativeDecode.filling a) (NativeDecode.filling_lawful a)
  (NativeDecode.filling b) (NativeDecode.filling_lawful b) e.2 (finish a b e).2
noncomputable def restricted : Term (homogeneousPath (equiv (liftedDecode (σ ≫ a)) (liftedDecode (σ ≫ b)))
    (equivSections _ _ ⟨(RecoveryEquivalenceWitness.reindexRecord e σ).1, (RecoveryEquivalenceWitness.reindexRecord e σ).2⟩)
    (equivSections _ _ ⟨(finish (σ ≫ a) (σ ≫ b) (RecoveryEquivalenceWitness.reindexRecord e σ)).1, (finish (σ ≫ a) (σ ≫ b) (RecoveryEquivalenceWitness.reindexRecord e σ)).2⟩)) :=
  retag (SeedEquivalencePaths.reindexedOfHomotopy σ e.1 (finish a b e).1
    (uaMapHomotopy a b e.1 e.2) (NativeDecode.filling a) (NativeDecode.filling_lawful a)
    (NativeDecode.filling b) (NativeDecode.filling_lawful b) e.2 (finish a b e).2)
    rfl (congrArg (fun r => equivSections _ _ ⟨r.1,r.2⟩) (finish_reindex a b e σ))
end SquareKit.Cubical.Presheaf.RecoveryUaEq

end RightUaEqRecords

section RightUaEqProjection
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryUaEq
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence SeedActualPrefix
universe u
variable {Γ Δ : Context.{u+1}} (a b : Γ ⟶ smallFamilyCodes.{u})
  (e : Σ f : liftedDecode a ⟶ liftedDecode b, HomotopyEquivalence f) (σ : Δ ⟶ Γ)
attribute [local irreducible] EquivalencePaths.mapLine uaMapHomotopy pathToMap pathToEquivalence HomotopyEquivalence.reindex
 theorem mapLine_native_reindex :
    EquivalencePaths.mapLine (Functor.whiskerLeft σ.mapElements e.1)
      (Functor.whiskerLeft σ.mapElements (finish a b e).1)
      (homogeneousReindex (uaMapHomotopy a b e.1 e.2) (liftSub (liftedDecode a) σ)) =
    EquivalencePaths.mapLine (RecoveryEquivalenceWitness.reindexRecord e σ).1
      (finish (σ ≫ a) (σ ≫ b) (RecoveryEquivalenceWitness.reindexRecord e σ)).1
      (uaMapHomotopy (σ ≫ a) (σ ≫ b) (RecoveryEquivalenceWitness.reindexRecord e σ).1
        (RecoveryEquivalenceWitness.reindexRecord e σ).2) :=
  GenericEquivalencePathReindex.mapLine_congr
    (f := Functor.whiskerLeft σ.mapElements e.1)
    (f' := (RecoveryEquivalenceWitness.reindexRecord e σ).1) rfl (congrArg Sigma.fst (finish_reindex a b e σ))
    (homogeneousReindex (uaMapHomotopy a b e.1 e.2) (liftSub (liftedDecode a) σ))
    (uaMapHomotopy (σ ≫ a) (σ ≫ b) (RecoveryEquivalenceWitness.reindexRecord e σ).1
      (RecoveryEquivalenceWitness.reindexRecord e σ).2)
    (SeedComparison.uaMapHomotopy_reindex a b e.1 e.2 σ)
attribute [local irreducible] fresh restricted SeedEquivalencePaths.reindexedOfHomotopy EquivalencePaths.ofHomotopy
 theorem restricted_project_body :
    pathApp (homogeneousPathMap (PropositionExtension.first (isEquiv (universalMap (liftedDecode (σ ≫ a)) (liftedDecode (σ ≫ b)))))
      (restricted a b e σ)) =
    EquivalencePaths.mapLine (RecoveryEquivalenceWitness.reindexRecord e σ).1
      (finish (σ ≫ a) (σ ≫ b) (RecoveryEquivalenceWitness.reindexRecord e σ)).1
      (uaMapHomotopy (σ ≫ a) (σ ≫ b) (RecoveryEquivalenceWitness.reindexRecord e σ).1
        (RecoveryEquivalenceWitness.reindexRecord e σ).2) := by
  unfold restricted
  exact (SeedEquivalencePaths.map_relabel_body
    (PropositionExtension.first (isEquiv (universalMap (liftedDecode (σ ≫ a)) (liftedDecode (σ ≫ b)))))
    (SeedEquivalencePaths.reindexedOfHomotopy σ e.1 (finish a b e).1
      (uaMapHomotopy a b e.1 e.2) (NativeDecode.filling a) (NativeDecode.filling_lawful a)
      (NativeDecode.filling b) (NativeDecode.filling_lawful b) e.2 (finish a b e).2)
    rfl (congrArg (fun r => equivSections _ _ ⟨r.1,r.2⟩) (finish_reindex a b e σ))).trans
    ((SeedEquivalencePaths.reindexedOfHomotopy_project_body σ e.1 (finish a b e).1
      (uaMapHomotopy a b e.1 e.2) (NativeDecode.filling a) (NativeDecode.filling_lawful a)
      (NativeDecode.filling b) (NativeDecode.filling_lawful b) e.2 (finish a b e).2).trans
      (mapLine_native_reindex a b e σ))
 theorem fresh_project_body :
    pathApp (homogeneousPathMap (PropositionExtension.first (isEquiv (universalMap (liftedDecode a) (liftedDecode b))))
      (fresh a b e)) = EquivalencePaths.mapLine e.1 (finish a b e).1 (uaMapHomotopy a b e.1 e.2) := by
  unfold fresh
  exact SeedEquivalencePaths.ofHomotopy_project_body e.1 (finish a b e).1
    (uaMapHomotopy a b e.1 e.2) (NativeDecode.filling a) (NativeDecode.filling_lawful a)
    (NativeDecode.filling b) (NativeDecode.filling_lawful b) e.2 (finish a b e).2
attribute [local irreducible] SeedEquivalencePaths.pathsOfEqualMapBodies
noncomputable def coherence : Term (homogeneousPath _ (restricted a b e σ)
    (fresh (σ ≫ a) (σ ≫ b) (RecoveryEquivalenceWitness.reindexRecord e σ))) :=
  SeedEquivalencePaths.pathsOfEqualMapBodies (NativeDecode.filling (σ ≫ a)) (NativeDecode.filling_lawful (σ ≫ a))
    (NativeDecode.filling (σ ≫ b)) (NativeDecode.filling_lawful (σ ≫ b)) _ _ _ _
    ((restricted_project_body a b e σ).trans (fresh_project_body (σ ≫ a) (σ ≫ b)
      (RecoveryEquivalenceWitness.reindexRecord e σ)).symm)
end SquareKit.Cubical.Presheaf.RecoveryUaEq

end RightUaEqProjection

section RightInverseProbe
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryRightInverse
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
universe u
variable {Γ Δ : Context.{u+1}} (a b : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
  (s : Term (reindex (equivalences a b) σ))
noncomputable def decoded := (equivReindexSections (liftedDecode a) (liftedDecode b) σ).symm s
noncomputable def compared := uaEquivalenceComparison (σ ≫ a) (σ ≫ b) (decoded a b σ s).1 (decoded a b σ s).2
attribute [local irreducible] uaEquivalenceComparison
 theorem body : pathApp (rightInverseAt a b σ s) =
    pathApp (homogeneousPathMap (equivReindexIso (liftedDecode a) (liftedDecode b) σ).inv
      (Term.map (NativePathSingleton.reverseIso _ _).hom (compared a b σ s))) := by
  unfold rightInverseAt
  rw [pathApp_lam]
  unfold encodedRoundtripAt
  rw [pathApp_lam]
  rfl
end SquareKit.Cubical.Presheaf.RecoveryRightInverse

end RightInverseProbe

section RightMappedProbe
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryRightInverse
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
    pathApp (Term.map (NativePathSingleton.reverseIso _ _).hom (compared a b σ s)) := by
  rw [map_body, body, map_body]
  exact Term.map_iso_roundtrip
    (Functor.isoWhiskerLeft (projection (interval Δ)).mapElements
      (equivReindexIso (liftedDecode a) (liftedDecode b) σ)).symm _
end SquareKit.Cubical.Presheaf.RecoveryRightInverse

end RightMappedProbe

section RightRecordsProbe
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryRightInverse
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
universe u
variable {Γ Δ Θ : Context.{u+1}} (a b : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
  (s : Term (reindex (equivalences a b) σ)) (τ : Θ ⟶ Δ)
theorem decoded_reindex : RecoveryEquivalenceWitness.reindexRecord (decoded a b σ s) τ =
    decoded a b (τ ≫ σ) (s.reindex τ) :=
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
end SquareKit.Cubical.Presheaf.RecoveryRightInverse
namespace SquareKit.Cubical.Presheaf.RecoveryEquivIsoComposition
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
end SquareKit.Cubical.Presheaf.RecoveryEquivIsoComposition

end RightRecordsProbe

section RightPresentation
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryRightPresentation
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence RecoveryRightInverse
universe u

theorem mapped_identity_body {Γ : Context.{u}} (A B : Family Γ)
    {x y : Term (equiv A B)} (p : Term (homogeneousPath (equiv A B) x y)) :
    pathApp (homogeneousPathMap (equivReindexIso A B (𝟙 Γ)).hom p) = pathApp p := by
  rw [map_body, RecoveryEquivIsoComposition.hom_id]
  rfl

variable {Γ Δ : Context.{u+1}} (a b : Γ ⟶ smallFamilyCodes.{u})
attribute [local irreducible] rightInverseAt compared uaEquivalenceComparison

theorem identity_body (s : Term (equivalences a b)) :
    pathApp (rightInverseAt a b (𝟙 Γ) s) =
      pathApp (Term.map (NativePathSingleton.reverseIso _ _).hom (compared a b (𝟙 Γ) s)) :=
  (mapped_identity_body (liftedDecode a) (liftedDecode b) (rightInverseAt a b (𝟙 Γ) s)).symm.trans
    (mapped_body a b (𝟙 Γ) s)

noncomputable def reverseBody
    (e : Σ f : liftedDecode a ⟶ liftedDecode b, HomotopyEquivalence f) :=
  pathApp (Term.map (NativePathSingleton.reverseIso _ _).hom (uaEquivalenceComparison a b e.1 e.2))

theorem identity_compared_body (s : Term (equivalences a b)) :
    pathApp (Term.map (NativePathSingleton.reverseIso _ _).hom (compared a b (𝟙 Γ) s)) =
      reverseBody a b (decoded a b (𝟙 Γ) s) := by
  unfold compared reverseBody
  rfl

theorem compared_body (σ : Δ ⟶ Γ) (s : Term (reindex (equivalences a b) σ)) :
    pathApp (Term.map (NativePathSingleton.reverseIso _ _).hom (compared a b σ s)) =
      reverseBody (σ ≫ a) (σ ≫ b) (decoded a b σ s) := by
  unfold compared reverseBody
  rfl

variable (σ : Δ ⟶ Γ) (s : Term (reindex (equivalences a b) σ))

theorem bodies :
    pathApp (homogeneousPathMap (equivReindexIso (liftedDecode a) (liftedDecode b) σ).hom
      (rightInverseAt a b σ s)) =
    pathApp (rightInverseAt (σ ≫ a) (σ ≫ b) (𝟙 Δ)
      (Term.map (equivReindexIso (liftedDecode a) (liftedDecode b) σ).hom s)) := by
  rw [mapped_body, identity_body, identity_compared_body, compared_body]
  exact congrArg (reverseBody (σ ≫ a) (σ ≫ b)) (decoded_mapped a b σ s).symm

theorem comparison :
    HEq (homogeneousPathMap (equivReindexIso (liftedDecode a) (liftedDecode b) σ).hom
      (rightInverseAt a b σ s))
      (rightInverseAt (σ ≫ a) (σ ≫ b) (𝟙 Δ)
        (Term.map (equivReindexIso (liftedDecode a) (liftedDecode b) σ).hom s)) :=
  heq_of_pathApp_eq _ _ (bodies a b σ s)
end SquareKit.Cubical.Presheaf.RecoveryRightPresentation

end RightPresentation

section RightReverseProbe
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryReverse
open CategoryTheory
universe u
variable {Γ Δ : Context.{u}} {A B : Family Γ} {x y : Term A}
 theorem body (p : Term (homogeneousPath A x y)) :
    pathApp (Term.map (NativePathSingleton.reverseIso x y).hom p) =
      (pathApp p).reindex (reverseInterval Γ) := rfl
 theorem reindex (p : Term (homogeneousPath A x y)) (σ : Δ ⟶ Γ) :
    homogeneousReindex (Term.map (NativePathSingleton.reverseIso x y).hom p) σ =
      Term.map (NativePathSingleton.reverseIso (x.reindex σ) (y.reindex σ)).hom
        (homogeneousReindex p σ) := rfl
 theorem map (f : A ⟶ B) (p : Term (homogeneousPath A x y)) :
    homogeneousPathMap f (Term.map (NativePathSingleton.reverseIso x y).hom p) =
      Term.map (NativePathSingleton.reverseIso (Term.map f x) (Term.map f y)).hom
        (homogeneousPathMap f p) := rfl
end SquareKit.Cubical.Presheaf.RecoveryReverse

end RightReverseProbe

section RightUaEqBodies
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryUaEq
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence SeedActualPrefix
universe u
variable {Γ Δ : Context.{u+1}} (a b : Γ ⟶ smallFamilyCodes.{u})
  (e : Σ f : liftedDecode a ⟶ liftedDecode b, HomotopyEquivalence f) (σ : Δ ⟶ Γ)
attribute [local irreducible] EquivalencePaths.ofHomotopy uaMapHomotopy pathToMap pathToEquivalence
 theorem actual_fresh : uaEquivalenceComparison a b e.1 e.2 = fresh a b e := rfl
 theorem restricted_body : pathApp (restricted a b e σ) =
    pathApp (homogeneousPathMap (equivReindexIso (liftedDecode a) (liftedDecode b) σ).hom
      (homogeneousReindex (fresh a b e) σ)) := by
  unfold restricted retag
  rw [pathApp_lam]
  unfold SeedEquivalencePaths.reindexedOfHomotopy
  rw [pathApp_lam]
  rfl
end SquareKit.Cubical.Presheaf.RecoveryUaEq

end RightUaEqBodies

section RightReverseBodies
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryUaEq
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence SeedActualPrefix
universe u
variable {Γ Δ : Context.{u+1}} (a b : Γ ⟶ smallFamilyCodes.{u})
  (e : Σ f : liftedDecode a ⟶ liftedDecode b, HomotopyEquivalence f) (σ : Δ ⟶ Γ)
attribute [local irreducible] fresh restricted
 theorem reversed_restricted_body :
    pathApp (homogeneousPathMap (equivReindexIso (liftedDecode a) (liftedDecode b) σ).hom
      (homogeneousReindex (Term.map (NativePathSingleton.reverseIso _ _).hom (fresh a b e)) σ)) =
    pathApp (Term.map (NativePathSingleton.reverseIso _ _).hom (restricted a b e σ)) := by
  rw [RecoveryReverse.reindex, RecoveryReverse.map, RecoveryReverse.body, RecoveryReverse.body]
  exact congrArg (fun t => t.reindex (reverseInterval Δ)) (restricted_body a b e σ).symm
end SquareKit.Cubical.Presheaf.RecoveryUaEq

end RightReverseBodies

section RightUaEqReverse
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryUaEq
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence SeedActualPrefix
universe u
variable {Γ Δ : Context.{u+1}} (a b : Γ ⟶ smallFamilyCodes.{u})
  (e : Σ f : liftedDecode a ⟶ liftedDecode b, HomotopyEquivalence f) (σ : Δ ⟶ Γ)
attribute [local irreducible] fresh restricted coherence
noncomputable def reversedCoherence :=
  homogeneousPathMap (NativePathSingleton.reverseIso _ _).hom (coherence a b e σ)
end SquareKit.Cubical.Presheaf.RecoveryUaEq

end RightUaEqReverse

section RightReindexBodies
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryRightInverse
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence SeedActualPrefix
universe u
variable {Γ Δ Θ : Context.{u+1}} (a b : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
  (s : Term (reindex (equivalences a b) σ)) (τ : Θ ⟶ Δ)
attribute [local irreducible] rightInverseAt compared uaEquivalenceComparison RecoveryUaEq.fresh
 theorem canonical_body :
    pathApp (homogeneousPathMap (equivReindexIso (liftedDecode a) (liftedDecode b) σ).hom
      (rightInverseAt a b σ s)) =
    pathApp (Term.map (NativePathSingleton.reverseIso _ _).hom
      (RecoveryUaEq.fresh (σ ≫ a) (σ ≫ b) (decoded a b σ s))) := by
  exact (mapped_body a b σ s).trans
    ((RecoveryRightPresentation.compared_body a b σ s).trans
      (congrArg (fun p => pathApp (Term.map (NativePathSingleton.reverseIso _ _).hom p))
        (RecoveryUaEq.actual_fresh (σ ≫ a) (σ ≫ b) (decoded a b σ s))))
 theorem nested_body :
    pathApp (homogeneousPathMap (equivReindexIso (liftedDecode (σ ≫ a)) (liftedDecode (σ ≫ b)) τ).hom
      (homogeneousReindex (homogeneousPathMap (equivReindexIso (liftedDecode a) (liftedDecode b) σ).hom
        (rightInverseAt a b σ s)) τ)) =
    pathApp (Term.map (NativePathSingleton.reverseIso _ _).hom
      (RecoveryUaEq.restricted (σ ≫ a) (σ ≫ b) (decoded a b σ s) τ)) :=
  (reindexMapBody τ _ _ _ (canonical_body a b σ s)).trans
    (RecoveryUaEq.reversed_restricted_body (σ ≫ a) (σ ≫ b) (decoded a b σ s) τ)
 theorem nested_composite_body :
    pathApp (homogeneousPathMap (equivReindexIso (liftedDecode (σ ≫ a)) (liftedDecode (σ ≫ b)) τ).hom
      (homogeneousReindex (homogeneousPathMap (equivReindexIso (liftedDecode a) (liftedDecode b) σ).hom
        (rightInverseAt a b σ s)) τ)) =
    pathApp (homogeneousPathMap (equivReindexIso (liftedDecode a) (liftedDecode b) (τ ≫ σ)).hom
      (homogeneousReindex (rightInverseAt a b σ s) τ)) := by
  exact reindexSquare_body τ _ _ _ (𝟙 _)
    ((RecoveryEquivIsoComposition.hom_comp (liftedDecode a) (liftedDecode b) σ τ).trans
      (Category.comp_id _).symm) (rightInverseAt a b σ s)
 theorem reindexed_body :
    pathApp (homogeneousPathMap (equivReindexIso (liftedDecode a) (liftedDecode b) (τ ≫ σ)).hom
      (homogeneousReindex (rightInverseAt a b σ s) τ)) =
    pathApp (Term.map (NativePathSingleton.reverseIso _ _).hom
      (RecoveryUaEq.restricted (σ ≫ a) (σ ≫ b) (decoded a b σ s) τ)) :=
  (nested_composite_body a b σ s τ).symm.trans (nested_body a b σ s τ)
end SquareKit.Cubical.Presheaf.RecoveryRightInverse

end RightReindexBodies

section RightReindexComparison
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryRightInverse
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence SeedActualPrefix
universe u
variable {Γ Δ Θ : Context.{u+1}} (a b : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
  (s : Term (reindex (equivalences a b) σ)) (τ : Θ ⟶ Δ)
noncomputable def canonicalReverseBody
    {Ξ : Context.{u+1}} (c d : Ξ ⟶ smallFamilyCodes.{u})
    (e : Σ f : liftedDecode c ⟶ liftedDecode d, HomotopyEquivalence f) :=
  pathApp (Term.map (NativePathSingleton.reverseIso _ _).hom (RecoveryUaEq.fresh c d e))
attribute [local irreducible] rightInverseAt RecoveryUaEq.fresh RecoveryUaEq.restricted RecoveryUaEq.reversedCoherence
 theorem fresh_reindexed_body :
    pathApp (homogeneousPathMap (equivReindexIso (liftedDecode a) (liftedDecode b) (τ ≫ σ)).hom
      (rightInverseAt a b (τ ≫ σ) (s.reindex τ))) =
    pathApp (Term.map (NativePathSingleton.reverseIso _ _).hom
      (RecoveryUaEq.fresh (τ ≫ σ ≫ a) (τ ≫ σ ≫ b)
        (RecoveryEquivalenceWitness.reindexRecord (decoded a b σ s) τ))) :=
  (canonical_body a b (τ ≫ σ) (s.reindex τ)).trans
    (congrArg (canonicalReverseBody (τ ≫ σ ≫ a) (τ ≫ σ ≫ b)) (decoded_reindex a b σ s τ).symm)
noncomputable def reindexComparison :=
  RecoveryHigherBodies.comparison
    (homogeneousPathMap (equivReindexIso (liftedDecode a) (liftedDecode b) (τ ≫ σ)).hom
      (homogeneousReindex (rightInverseAt a b σ s) τ))
    (homogeneousPathMap (equivReindexIso (liftedDecode a) (liftedDecode b) (τ ≫ σ)).hom
      (rightInverseAt a b (τ ≫ σ) (s.reindex τ)))
    _ _ (RecoveryUaEq.reversedCoherence (σ ≫ a) (σ ≫ b) (decoded a b σ s) τ)
    (reindexed_body a b σ s τ) (fresh_reindexed_body a b σ s τ)
end SquareKit.Cubical.Presheaf.RecoveryRightInverse

end RightReindexComparison
