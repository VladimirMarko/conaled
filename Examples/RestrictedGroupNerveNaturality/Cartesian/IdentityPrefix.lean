import Examples.RestrictedGroupNerveNaturality.Cartesian.IdentityComparison

/- IdentityInputHEq -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.SeedTransport
open CategoryTheory SmallUniverse SmallUniverse.NativeUnivalence
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
attribute [local irreducible] identityInput
theorem identityInput_reindex :
    HEq (homogeneousReindex (identityInput a) (liftSub (liftedDecode a) σ)) (identityInput (σ ≫ a)) :=
  heq_of_pathApp_eq _ _ (identityInput_body_reindex a σ).symm
end SquareKit.Cubical.Cartesian.SeedTransport
end

/- PrefixRecords -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.SeedActualPrefix
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
noncomputable def startRecord := (⟨𝟙 (liftedDecode a), HomotopyEquivalence.ofIso (Iso.refl _) (NativeDecode.filling a) (NativeDecode.filling_lawful a)⟩ :
  Σ f : liftedDecode a ⟶ liftedDecode a, HomotopyEquivalence f)
noncomputable def finishRecord := (⟨pathToMap (homogeneousRefl (term a)), pathToEquivalence (homogeneousRefl (term a))⟩ :
  Σ f : liftedDecode a ⟶ liftedDecode a, HomotopyEquivalence f)
theorem startRecord_reindex : RecoveryEquivalenceWitness.reindexRecord (startRecord a) σ = startRecord (σ ≫ a) :=
  Sigma.ext rfl (heq_of_eq (HomotopyEquivalence.ofIso_reindex (Iso.refl (liftedDecode a)) (NativeDecode.filling a) (NativeDecode.filling_lawful a) σ))
theorem finishRecord_reindex : RecoveryEquivalenceWitness.reindexRecord (finishRecord a) σ = finishRecord (σ ≫ a) :=
  Sigma.ext (pathToMap_reindex (homogeneousRefl (term a)) σ)
    (pathToEquivalence_reindex (homogeneousRefl (term a)) σ)
attribute [local irreducible] EquivalencePaths.ofHomotopy SeedEquivalencePaths.rebuiltOfHomotopy SeedTransport.identityInput pathToMap pathToEquivalence HomotopyEquivalence.reindex HomotopyEquivalence.ofIso
noncomputable def fresh := EquivalencePaths.ofHomotopy (startRecord a).1 (finishRecord a).1
  (SeedTransport.identityInput a) (NativeDecode.filling a) (NativeDecode.filling_lawful a)
  (NativeDecode.filling a) (NativeDecode.filling_lawful a) (startRecord a).2 (finishRecord a).2
noncomputable def rebuilt := SeedEquivalencePaths.rebuiltOfHomotopy σ (startRecord a).1 (finishRecord a).1
  (SeedTransport.identityInput a) (NativeDecode.filling a) (NativeDecode.filling_lawful a)
  (NativeDecode.filling a) (NativeDecode.filling_lawful a) (startRecord a).2 (finishRecord a).2
end SquareKit.Cubical.Cartesian.SeedActualPrefix

namespace SquareKit.Cubical.Cartesian.SeedActualPrefix
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
universe u
private theorem ofHomotopy_record_heq {Ξ : Context.{u+1}} {C D : Family Ξ}
    (F : Filling C) (hF : F.Lawful) (G : Filling D) (hG : G.Lawful)
    (e e' d d' : Σ f : C ⟶ D, HomotopyEquivalence f) (he : e = e') (hd : d = d')
    (H : Term (homogeneousPath (reindex D (projection C))
      (Term.map (Functor.whiskerLeft (projection C).mapElements e.1) (generic C))
      (Term.map (Functor.whiskerLeft (projection C).mapElements d.1) (generic C))))
    (H' : Term (homogeneousPath (reindex D (projection C))
      (Term.map (Functor.whiskerLeft (projection C).mapElements e'.1) (generic C))
      (Term.map (Functor.whiskerLeft (projection C).mapElements d'.1) (generic C)))) (hH : HEq H H') :
    HEq (EquivalencePaths.ofHomotopy e.1 d.1 H F hF G hG e.2 d.2)
      (EquivalencePaths.ofHomotopy e'.1 d'.1 H' F hF G hG e'.2 d'.2) := by
  cases he
  cases hd
  cases eq_of_heq hH
  rfl
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
attribute [local irreducible] EquivalencePaths.ofHomotopy SeedTransport.identityInput pathToMap pathToEquivalence NativeDecode.filling HomotopyEquivalence.ofIso HomotopyEquivalence.reindex
end SquareKit.Cubical.Cartesian.SeedActualPrefix
namespace SquareKit.Cubical.Cartesian.SeedActualPrefix
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
noncomputable def restricted : Term (homogeneousPath (equiv (liftedDecode (σ ≫ a)) (liftedDecode (σ ≫ a)))
    (equivSections (liftedDecode (σ ≫ a)) (liftedDecode (σ ≫ a)) (startRecord (σ ≫ a)))
    (equivSections (liftedDecode (σ ≫ a)) (liftedDecode (σ ≫ a)) (finishRecord (σ ≫ a)))) :=
  retag (SeedEquivalencePaths.reindexedOfHomotopy σ (startRecord a).1 (finishRecord a).1
    (SeedTransport.identityInput a) (NativeDecode.filling a) (NativeDecode.filling_lawful a)
    (NativeDecode.filling a) (NativeDecode.filling_lawful a) (startRecord a).2 (finishRecord a).2)
    (congrArg (equivSections _ _) (startRecord_reindex a σ))
    (congrArg (equivSections _ _) (finishRecord_reindex a σ))
end SquareKit.Cubical.Cartesian.SeedActualPrefix
namespace SquareKit.Cubical.Cartesian.SeedActualPrefix
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
universe u
private theorem mapLine_record_eq {Ξ : Context.{u+1}} {C D : Family Ξ}
    (e e' d d' : Σ f : C ⟶ D, HomotopyEquivalence f) (he : e = e') (hd : d = d')
    (H : Term (homogeneousPath (reindex D (projection C))
      (Term.map (Functor.whiskerLeft (projection C).mapElements e.1) (generic C))
      (Term.map (Functor.whiskerLeft (projection C).mapElements d.1) (generic C))))
    (H' : Term (homogeneousPath (reindex D (projection C))
      (Term.map (Functor.whiskerLeft (projection C).mapElements e'.1) (generic C))
      (Term.map (Functor.whiskerLeft (projection C).mapElements d'.1) (generic C)))) (hH : HEq H H') :
    EquivalencePaths.mapLine e.1 d.1 H = EquivalencePaths.mapLine e'.1 d'.1 H' := by
  cases he
  cases hd
  cases eq_of_heq hH
  rfl
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
attribute [local irreducible] EquivalencePaths.mapLine SeedTransport.identityInput pathToMap HomotopyEquivalence.reindex
 theorem mapLine_identity_reindex :
    EquivalencePaths.mapLine (Functor.whiskerLeft σ.mapElements (startRecord a).1)
      (Functor.whiskerLeft σ.mapElements (finishRecord a).1)
      (homogeneousReindex (SeedTransport.identityInput a) (liftSub (liftedDecode a) σ)) =
    EquivalencePaths.mapLine (startRecord (σ ≫ a)).1 (finishRecord (σ ≫ a)).1
      (SeedTransport.identityInput (σ ≫ a)) :=
  mapLine_record_eq (RecoveryEquivalenceWitness.reindexRecord (startRecord a) σ) (startRecord (σ ≫ a))
    (RecoveryEquivalenceWitness.reindexRecord (finishRecord a) σ) (finishRecord (σ ≫ a))
    (startRecord_reindex a σ) (finishRecord_reindex a σ) _ _ (SeedTransport.identityInput_reindex a σ)
end SquareKit.Cubical.Cartesian.SeedActualPrefix
end

/- PrefixProjection -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.SeedActualPrefix
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
attribute [local irreducible] EquivalencePaths.ofHomotopy fresh restricted SeedEquivalencePaths.reindexedOfHomotopy EquivalencePaths.mapLine SeedTransport.identityInput pathToMap HomotopyEquivalence.reindex
 theorem restricted_project_body :
    pathApp (homogeneousPathMap (PropositionExtension.first (isEquiv (universalMap (liftedDecode (σ ≫ a)) (liftedDecode (σ ≫ a)))))
      (restricted a σ)) =
    EquivalencePaths.mapLine (startRecord (σ ≫ a)).1 (finishRecord (σ ≫ a)).1 (SeedTransport.identityInput (σ ≫ a)) := by
  unfold restricted
  exact (SeedEquivalencePaths.map_relabel_body
    (PropositionExtension.first (isEquiv (universalMap (liftedDecode (σ ≫ a)) (liftedDecode (σ ≫ a)))))
    (SeedEquivalencePaths.reindexedOfHomotopy σ (startRecord a).1 (finishRecord a).1
      (SeedTransport.identityInput a) (NativeDecode.filling a) (NativeDecode.filling_lawful a)
      (NativeDecode.filling a) (NativeDecode.filling_lawful a) (startRecord a).2 (finishRecord a).2)
    (congrArg (equivSections _ _) (startRecord_reindex a σ))
    (congrArg (equivSections _ _) (finishRecord_reindex a σ))).trans
    ((SeedEquivalencePaths.reindexedOfHomotopy_project_body σ (startRecord a).1 (finishRecord a).1
      (SeedTransport.identityInput a) (NativeDecode.filling a) (NativeDecode.filling_lawful a)
      (NativeDecode.filling a) (NativeDecode.filling_lawful a) (startRecord a).2 (finishRecord a).2).trans
      (mapLine_identity_reindex a σ))
 theorem fresh_project_body :
    pathApp (homogeneousPathMap (PropositionExtension.first (isEquiv (universalMap (liftedDecode a) (liftedDecode a))))
      (fresh a)) =
    EquivalencePaths.mapLine (startRecord a).1 (finishRecord a).1 (SeedTransport.identityInput a) := by
  unfold fresh
  exact SeedEquivalencePaths.ofHomotopy_project_body (startRecord a).1 (finishRecord a).1
    (SeedTransport.identityInput a) (NativeDecode.filling a) (NativeDecode.filling_lawful a)
    (NativeDecode.filling a) (NativeDecode.filling_lawful a) (startRecord a).2 (finishRecord a).2
attribute [local irreducible] SeedEquivalencePaths.pathsOfEqualMapBodies
noncomputable def equivCoherence : Term (homogeneousPath _ (restricted a σ) (fresh (σ ≫ a))) :=
  SeedEquivalencePaths.pathsOfEqualMapBodies (NativeDecode.filling (σ ≫ a)) (NativeDecode.filling_lawful (σ ≫ a))
    (NativeDecode.filling (σ ≫ a)) (NativeDecode.filling_lawful (σ ≫ a)) _ _ _ _
    ((restricted_project_body a σ).trans (fresh_project_body (σ ≫ a)).symm)
end SquareKit.Cubical.Cartesian.SeedActualPrefix
end

/- PrefixForm -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.SeedActualPrefix
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
universe u
variable {Γ : Context.{u+1}} (a b : Γ ⟶ smallFamilyCodes.{u})
  (f : liftedDecode a ⟶ liftedDecode b) (E : HomotopyEquivalence f)
  (p : Term (paths a b))
  (H : Term (homogeneousPath (reindex (liftedDecode b) (projection (liftedDecode a)))
    (Term.map (Functor.whiskerLeft (projection (liftedDecode a)).mapElements f) (generic (liftedDecode a)))
    (Term.map (Functor.whiskerLeft (projection (liftedDecode a)).mapElements (pathToMap p)) (generic (liftedDecode a)))))
attribute [local irreducible] EquivalencePaths.ofHomotopy homogeneousPathMap pathToMap pathToEquivalence
 theorem transportPrefix_retag : SeedUaChain.transportPrefix a b f E p H =
    retag (homogeneousPathMap (equivToPath a b)
      (EquivalencePaths.ofHomotopy f (pathToMap p) H
        (NativeDecode.filling a) (NativeDecode.filling_lawful a)
        (NativeDecode.filling b) (NativeDecode.filling_lawful b) E (pathToEquivalence p)))
      (equivToPath_beta f E)
      (congrArg (Term.map (equivToPath a b)) (pathToEquiv_beta p)) := rfl
end SquareKit.Cubical.Cartesian.SeedActualPrefix
end

/- HigherMap -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.SeedActualPrefix
open CategoryTheory
universe u
variable {Ξ : Context.{u+1}} {C D : Family Ξ} (f : C ⟶ D) {z w : Term C}
noncomputable def mapHigher (p q : Term (homogeneousPath C z w)) (H : Term (homogeneousPath _ p q)) :
    Term (homogeneousPath _ (homogeneousPathMap f p) (homogeneousPathMap f q)) := by
  let h := homogeneousPathMap (HomotopyLevels.pathMap f z w) H
  exact pathLam (pathApp h)
    ((pathApp_zero h).trans (StructureIdentity.Coherence.Coded.pathMap_eq f p))
    ((pathApp_one h).trans (StructureIdentity.Coherence.Coded.pathMap_eq f q))
end SquareKit.Cubical.Cartesian.SeedActualPrefix
end

/- MapSquare -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.SeedActualPrefix
open CategoryTheory
universe u
variable {Ξ : Context.{u+1}} {A B C D : Family Ξ}
theorem mapSquare (f : A ⟶ B) (g : B ⟶ D) (h : A ⟶ C) (k : C ⟶ D)
    (e : f ≫ g = h ≫ k) {x y : Term A} (p : Term (homogeneousPath A x y)) :
    HEq (homogeneousPathMap g (homogeneousPathMap f p))
      (homogeneousPathMap k (homogeneousPathMap h p)) := by
  apply heq_of_pathApp_eq
  simp only [homogeneousPathMap, pathApp_lam]
  exact congrArg (fun m => Term.map (Functor.whiskerLeft (projection (interval Ξ)).mapElements m) (pathApp p)) e
end SquareKit.Cubical.Cartesian.SeedActualPrefix
end

/- MapReindex -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.SeedActualPrefix
open CategoryTheory
universe u
variable {Γ Δ : Context.{u+1}} {A B : Family Γ} {C D : Family Δ}
theorem homogeneousPathMap_reindex (σ : Δ ⟶ Γ) (f : A ⟶ B)
    {x y : Term A} (p : Term (homogeneousPath A x y)) :
    homogeneousReindex (homogeneousPathMap f p) σ =
      homogeneousPathMap (Functor.whiskerLeft σ.mapElements f) (homogeneousReindex p σ) := by
  apply pathApp_injective
  rfl
theorem reindexSquare (σ : Δ ⟶ Γ) (f : A ⟶ B) (j : reindex B σ ⟶ D)
    (i : reindex A σ ⟶ C) (g : C ⟶ D)
    (h : Functor.whiskerLeft σ.mapElements f ≫ j = i ≫ g)
    {x y : Term A} (p : Term (homogeneousPath A x y)) :
    HEq (homogeneousPathMap j (homogeneousReindex (homogeneousPathMap f p) σ))
      (homogeneousPathMap g (homogeneousPathMap i (homogeneousReindex p σ))) := by
  rw [homogeneousPathMap_reindex]
  exact mapSquare _ _ _ _ h _
end SquareKit.Cubical.Cartesian.SeedActualPrefix
end

/- BodyMaps -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.SeedActualPrefix
open CategoryTheory
universe u
variable {Γ Δ : Context.{u+1}} {A B : Family Γ}
theorem mapBody (f : A ⟶ B) {x y x' y' : Term A}
    (p : Term (homogeneousPath A x y)) (q : Term (homogeneousPath A x' y'))
    (h : pathApp p = pathApp q) : pathApp (homogeneousPathMap f p) = pathApp (homogeneousPathMap f q) := by
  simp only [homogeneousPathMap, pathApp_lam, h]
theorem reindexMapBody (σ : Δ ⟶ Γ) {D : Family Δ} (j : reindex A σ ⟶ D)
    {x y x' y' : Term A} (p : Term (homogeneousPath A x y)) (q : Term (homogeneousPath A x' y'))
    (h : pathApp p = pathApp q) :
    pathApp (homogeneousPathMap j (homogeneousReindex p σ)) =
    pathApp (homogeneousPathMap j (homogeneousReindex q σ)) := by
  apply mapBody
  exact congrArg (fun t => Term.reindex t (liftSub (interval Γ) σ)) h
 theorem reindexSquare_body {C D : Family Δ} (σ : Δ ⟶ Γ) (f : A ⟶ B)
    (j : reindex B σ ⟶ D) (i : reindex A σ ⟶ C) (g : C ⟶ D)
    (h : Functor.whiskerLeft σ.mapElements f ≫ j = i ≫ g)
    {x y : Term A} (p : Term (homogeneousPath A x y)) :
    pathApp (homogeneousPathMap j (homogeneousReindex (homogeneousPathMap f p) σ)) =
    pathApp (homogeneousPathMap g (homogeneousPathMap i (homogeneousReindex p σ))) := by
  rw [homogeneousPathMap_reindex]
  simp only [homogeneousPathMap, pathApp_lam]
  exact congrArg (fun m => Term.map (Functor.whiskerLeft (projection (interval Δ)).mapElements m)
    (pathApp (homogeneousReindex p σ))) h
end SquareKit.Cubical.Cartesian.SeedActualPrefix
end

/- PrefixBodyDirect -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.SeedActualPrefix
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
noncomputable def prefixFromEq
    (p : Term (homogeneousPath (equiv (liftedDecode a) (liftedDecode a))
      (equivSections _ _ (startRecord a)) (equivSections _ _ (finishRecord a)))) :
    Term (homogeneousPath (paths a a) (ua a a (startRecord a).1 (startRecord a).2)
      (roundtrip a a (homogeneousRefl (term a)))) :=
  retag (homogeneousPathMap (equivToPath a a) p)
    (equivToPath_beta (startRecord a).1 (startRecord a).2)
    (congrArg (Term.map (equivToPath a a)) (pathToEquiv_beta (homogeneousRefl (term a))))
attribute [local irreducible] EquivalencePaths.ofHomotopy SeedTransport.identityInput
  pathToMap pathToEquivalence NativeDecode.filling HomotopyEquivalence.ofIso
  homogeneousPathMap equivToPath ua
 theorem prefixFromEq_fresh : prefixFromEq a (fresh a) = SeedUaChain.identityPrefix a := by
  exact (transportPrefix_retag a a (𝟙 _) (HomotopyEquivalence.ofIso (Iso.refl _) (NativeDecode.filling a) (NativeDecode.filling_lawful a))
    (homogeneousRefl (term a)) (SeedTransport.identityInput a)).symm
end SquareKit.Cubical.Cartesian.SeedActualPrefix
end

/- PrefixBody -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

namespace SquareKit.Cubical.Cartesian.SeedActualPrefix
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
attribute [local irreducible] EquivalencePaths.ofHomotopy SeedTransport.identityInput pathToMap pathToEquivalence
  NativeDecode.filling HomotopyEquivalence.ofIso homogeneousPathMap equivToPath ua
 theorem prefixFromEq_body
    (p : Term (homogeneousPath (equiv (liftedDecode a) (liftedDecode a))
      (equivSections _ _ (startRecord a)) (equivSections _ _ (finishRecord a)))) :
    pathApp (prefixFromEq a p) = pathApp (homogeneousPathMap (equivToPath a a) p) := by
  unfold prefixFromEq retag
  rw [pathApp_lam]
 theorem identityPrefix_body : pathApp (SeedUaChain.identityPrefix a) =
    pathApp (homogeneousPathMap (equivToPath a a) (fresh a)) := by
  exact (congrArg pathApp (prefixFromEq_fresh a)).symm.trans (prefixFromEq_body a (fresh a))
 theorem restricted_body : pathApp (restricted a σ) =
    pathApp (homogeneousPathMap (equivReindexIso (liftedDecode a) (liftedDecode a) σ).hom
      (homogeneousReindex (fresh a) σ)) := by
  unfold restricted retag
  rw [pathApp_lam]
  unfold SeedEquivalencePaths.reindexedOfHomotopy
  rw [pathApp_lam]
  rfl
end SquareKit.Cubical.Cartesian.SeedActualPrefix
namespace SquareKit.Cubical.Cartesian.SeedActualPrefix
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
attribute [local irreducible] SeedUaChain.identityPrefix fresh restricted prefixFromEq
 theorem actualPrefix_reindex_body :
    pathApp (reindexComparison (SeedUaChain.identityPrefix a) σ) =
    pathApp (prefixFromEq (σ ≫ a) (restricted a σ)) := by
  calc
    _ = pathApp (homogeneousPathMap (SeedUaChain.pathIso a a σ).hom
        (homogeneousReindex (homogeneousPathMap (equivToPath a a) (fresh a)) σ)) :=
      reindexMapBody σ _ _ _ (identityPrefix_body a)
    _ = pathApp (homogeneousPathMap (equivToPath (σ ≫ a) (σ ≫ a))
        (homogeneousPathMap (equivReindexIso (liftedDecode a) (liftedDecode a) σ).hom
          (homogeneousReindex (fresh a) σ))) :=
      reindexSquare_body σ _ _ _ _ (uaMap_square a a σ) (fresh a)
    _ = pathApp (homogeneousPathMap (equivToPath (σ ≫ a) (σ ≫ a)) (restricted a σ)) :=
      mapBody _ _ _ (restricted_body a σ).symm
    _ = _ := (prefixFromEq_body (σ ≫ a) (restricted a σ)).symm
 theorem identityUa_reindex :
    reindexPath (ua a a (startRecord a).1 (startRecord a).2) σ =
      ua (σ ≫ a) (σ ≫ a) (startRecord (σ ≫ a)).1 (startRecord (σ ≫ a)).2 := by
  unfold startRecord
  rw [ua_reindex, HomotopyEquivalence.ofIso_reindex]
  rfl
noncomputable def alignedPrefix : Term (homogeneousPath (paths (σ ≫ a) (σ ≫ a))
    (ua (σ ≫ a) (σ ≫ a) (startRecord (σ ≫ a)).1 (startRecord (σ ≫ a)).2)
    (roundtrip (σ ≫ a) (σ ≫ a) (homogeneousRefl (term (σ ≫ a))))) :=
  retag (reindexComparison (SeedUaChain.identityPrefix a) σ) (identityUa_reindex a σ)
    (roundtrip_reindex a a σ (homogeneousRefl (term a)))
end SquareKit.Cubical.Cartesian.SeedActualPrefix
end

/- MappedRetag -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.SeedActualPrefix
open CategoryTheory
universe u
variable {Γ : Context.{u+1}} {C D : Family Γ} (f : C ⟶ D)
  {x y : Term C} {x' y' : Term D}
def mapRetagMap (hx : Term.map f x = x') (hy : Term.map f y = y') :
    homogeneousPath C x y ⟶ homogeneousPath D x' y' :=
  HomotopyLevels.pathMap f x y ≫ retagMap hx hy
 theorem mapRetagMap_apply (hx : Term.map f x = x') (hy : Term.map f y = y')
    (p : Term (homogeneousPath C x y)) :
    Term.map (mapRetagMap f hx hy) p = retag (homogeneousPathMap f p) hx hy := by
  change Term.map (retagMap hx hy) (Term.map (HomotopyLevels.pathMap f x y) p) = _
  rw [StructureIdentity.Coherence.Coded.pathMap_eq f p]
  exact retagMap_apply _ hx hy
noncomputable def mapAndRelabel (H : Term (homogeneousPath C x y))
    (hx : Term.map f x = x') (hy : Term.map f y = y') :
    Term (homogeneousPath D x' y') := retag (homogeneousPathMap f H) hx hy
end SquareKit.Cubical.Cartesian.SeedActualPrefix
end

/- PrefixMapCore -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.SeedActualPrefix
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
attribute [local irreducible] fresh restricted equivCoherence SeedUaChain.identityPrefix prefixFromEq
noncomputable def prefixMap :
    homogeneousPath (equiv (liftedDecode a) (liftedDecode a))
      (equivSections _ _ (startRecord a)) (equivSections _ _ (finishRecord a)) ⟶
    homogeneousPath (paths a a) (ua a a (startRecord a).1 (startRecord a).2)
      (roundtrip a a (homogeneousRefl (term a))) :=
  mapRetagMap (equivToPath a a)
    (equivToPath_beta (startRecord a).1 (startRecord a).2)
    (congrArg (Term.map (equivToPath a a)) (pathToEquiv_beta (homogeneousRefl (term a))))
 theorem prefixMap_apply
    (p : Term (homogeneousPath (equiv (liftedDecode a) (liftedDecode a))
      (equivSections _ _ (startRecord a)) (equivSections _ _ (finishRecord a)))) :
    Term.map (prefixMap a) p = prefixFromEq a p := by
  unfold prefixMap prefixFromEq
  exact mapRetagMap_apply (equivToPath a a)
    (equivToPath_beta (startRecord a).1 (startRecord a).2)
    (congrArg (Term.map (equivToPath a a)) (pathToEquiv_beta (homogeneousRefl (term a)))) p
end SquareKit.Cubical.Cartesian.SeedActualPrefix
end

/- PrefixFormMap -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.SeedActualPrefix
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
universe u
variable {Γ : Context.{u+1}} (a b : Γ ⟶ smallFamilyCodes.{u})
  (f : liftedDecode a ⟶ liftedDecode b) (E : HomotopyEquivalence f)
  (p : Term (paths a b))
  (H : Term (homogeneousPath (reindex (liftedDecode b) (projection (liftedDecode a)))
    (Term.map (Functor.whiskerLeft (projection (liftedDecode a)).mapElements f) (generic (liftedDecode a)))
    (Term.map (Functor.whiskerLeft (projection (liftedDecode a)).mapElements (pathToMap p)) (generic (liftedDecode a)))))
attribute [local irreducible] EquivalencePaths.ofHomotopy homogeneousPathMap pathToMap pathToEquivalence
noncomputable def transportPrefixMap := mapRetagMap (equivToPath a b)
  (equivToPath_beta f E) (congrArg (Term.map (equivToPath a b)) (pathToEquiv_beta p))
 theorem transportPrefixMap_at :
    Term.map (transportPrefixMap a b f E p)
      (EquivalencePaths.ofHomotopy f (pathToMap p) H
        (NativeDecode.filling a) (NativeDecode.filling_lawful a)
        (NativeDecode.filling b) (NativeDecode.filling_lawful b) E (pathToEquivalence p)) =
    SeedUaChain.transportPrefix a b f E p H :=
  (mapRetagMap_apply (equivToPath a b) (equivToPath_beta f E)
    (congrArg (Term.map (equivToPath a b)) (pathToEquiv_beta p)) _).trans
    (transportPrefix_retag a b f E p H).symm
end SquareKit.Cubical.Cartesian.SeedActualPrefix
end

/- PrefixMap -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.SeedActualPrefix
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
attribute [local irreducible] EquivalencePaths.ofHomotopy SeedTransport.identityInput pathToMap pathToEquivalence NativeDecode.filling HomotopyEquivalence.ofIso homogeneousPathMap equivToPath ua
 theorem prefixMap_fresh : Term.map (prefixMap a) (fresh a) = SeedUaChain.identityPrefix a := by
  exact transportPrefixMap_at a a (𝟙 _) (HomotopyEquivalence.ofIso (Iso.refl _) (NativeDecode.filling a) (NativeDecode.filling_lawful a))
    (homogeneousRefl (term a)) (SeedTransport.identityInput a)
attribute [local irreducible] fresh restricted equivCoherence SeedUaChain.identityPrefix prefixFromEq prefixMap

noncomputable def mappedPrefixCoherence :=
  mapAndRelabel (prefixMap (σ ≫ a)) (equivCoherence a σ)
    (prefixMap_apply (σ ≫ a) (restricted a σ))
    (prefixMap_fresh (σ ≫ a))
 theorem alignedPrefix_eq : alignedPrefix a σ = prefixFromEq (σ ≫ a) (restricted a σ) := by
  apply pathApp_injective
  unfold alignedPrefix retag
  rw [pathApp_lam]
  exact actualPrefix_reindex_body a σ
noncomputable def actualPrefixCoherence :=
  retag (mappedPrefixCoherence a σ) (alignedPrefix_eq a σ).symm rfl
end SquareKit.Cubical.Cartesian.SeedActualPrefix
end
