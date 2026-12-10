import SquareKit.Internal.Cubical.StructureMapNaturality.Substitution
import SquareKit.Internal.Cubical.NativePathWhiskering
import Examples.RestrictedGroupNerveNaturality.Original.EquivalencePaths
import Examples.RestrictedGroupNerveNaturality.Original.Transport

section SquaresOnly
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.SeedActualPrefix
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
universe u
private theorem iso_square {C : Type*} [Category C] {A A' B B' : C}
    (i : A ≅ A') (j : B ≅ B') (f : A ⟶ B) (g : A' ⟶ B')
    (h : i.inv ≫ f ≫ j.hom = g) : f ≫ j.hom = i.hom ≫ g := by
  rw [← h]
  simp only [← Category.assoc, i.hom_inv_id, Category.id_comp]
variable {Γ Δ : Context.{u+1}} (a b : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
theorem uaMap_square :
    Functor.whiskerLeft σ.mapElements (equivToPath a b) ≫ (pathReindexIso (reindex (family Γ) (projection (interval Γ))) (term a) (term b) σ).hom =
      (equivReindexIso (liftedDecode a) (liftedDecode b) σ).hom ≫ equivToPath (σ ≫ a) (σ ≫ b) :=
  iso_square (equivReindexIso (liftedDecode a) (liftedDecode b) σ) (pathReindexIso (reindex (family Γ) (projection (interval Γ))) (term a) (term b) σ) _ _
    (equivToPath_conjugate_reindex a b σ)
theorem decodeMap_square :
    Functor.whiskerLeft σ.mapElements (pathToEquiv a b) ≫ (equivReindexIso (liftedDecode a) (liftedDecode b) σ).hom =
      (pathReindexIso (reindex (family Γ) (projection (interval Γ))) (term a) (term b) σ).hom ≫ pathToEquiv (σ ≫ a) (σ ≫ b) :=
  iso_square (pathReindexIso (reindex (family Γ) (projection (interval Γ))) (term a) (term b) σ) (equivReindexIso (liftedDecode a) (liftedDecode b) σ) _ _
    (pathToEquiv_conjugate_reindex a b σ)
end SquareKit.Cubical.Presheaf.SeedActualPrefix
namespace SquareKit.Cubical.Presheaf.SeedActualPrefix
open CategoryTheory
universe u
variable {Ξ : Context.{u+1}} {C : Family Ξ} {x y x' y' : Term C}
def retag (p : Term (homogeneousPath C x y)) (hx : x = x') (hy : y = y') : Term (homogeneousPath C x' y') :=
  pathLam (pathApp p) ((pathApp_zero p).trans hx) ((pathApp_one p).trans hy)
def retagMap (hx : x = x') (hy : y = y') : homogeneousPath C x y ⟶ homogeneousPath C x' y' :=
  eqToHom (congrArg₂ (homogeneousPath C) hx hy)
theorem retagMap_apply (p : Term (homogeneousPath C x y)) (hx : x = x') (hy : y = y') :
    Term.map (retagMap hx hy) p = retag p hx hy := by
  cases hx
  cases hy
  exact (pathLam_app p).symm
theorem retag_heq (p : Term (homogeneousPath C x y)) (hx : x = x') (hy : y = y') : HEq (retag p hx hy) p := by
  cases hx
  cases hy
  exact heq_of_eq (pathLam_app p)
noncomputable def retagHigherRight (p q : Term (homogeneousPath C x y)) (r : Term (homogeneousPath C x' y'))
    (hx : x = x') (hy : y = y') (hr : HEq q r) (H : Term (homogeneousPath _ p q)) :
    Term (homogeneousPath _ (retag p hx hy) r) := by
  let h := homogeneousPathMap (retagMap hx hy) H
  have hq : retag q hx hy = r := eq_of_heq ((retag_heq q hx hy).trans hr)
  exact pathLam (pathApp h) ((pathApp_zero h).trans (retagMap_apply p hx hy))
    ((pathApp_one h).trans ((retagMap_apply q hx hy).trans hq))
end SquareKit.Cubical.Presheaf.SeedActualPrefix
namespace SquareKit.Cubical.Presheaf.SeedActualPrefix
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
universe u
variable {Γ Δ : Context.{u+1}} (a b : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
noncomputable def roundtrip (p : Term (paths a b)) := Term.map (equivToPath a b) (Term.map (pathToEquiv a b) p)
theorem roundtrip_reindex (p : Term (paths a b)) :
    reindexPath (roundtrip a b p) σ = roundtrip (σ ≫ a) (σ ≫ b) (reindexPath p σ) := by
  let Jp := pathReindexIso (reindex (family Γ) (projection (interval Γ))) (term a) (term b) σ
  let Je := equivReindexIso (liftedDecode a) (liftedDecode b) σ
  let oldDecode := Functor.whiskerLeft σ.mapElements (pathToEquiv a b)
  let oldUa := Functor.whiskerLeft σ.mapElements (equivToPath a b)
  have hs : oldDecode ≫ oldUa ≫ Jp.hom = Jp.hom ≫ pathToEquiv (σ ≫ a) (σ ≫ b) ≫ equivToPath (σ ≫ a) (σ ≫ b) := by
    calc
      oldDecode ≫ oldUa ≫ Jp.hom = oldDecode ≫ Je.hom ≫ equivToPath (σ ≫ a) (σ ≫ b) :=
        congrArg (fun k => oldDecode ≫ k) (uaMap_square a b σ)
      _ = Jp.hom ≫ pathToEquiv (σ ≫ a) (σ ≫ b) ≫ equivToPath (σ ≫ a) (σ ≫ b) := by
        rw [← Category.assoc, decodeMap_square a b σ, Category.assoc]
  exact congrArg (fun k => Term.map k (p.reindex σ)) hs
end SquareKit.Cubical.Presheaf.SeedActualPrefix

end SquaresOnly

section PrefixRecords
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.SeedActualPrefix
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
noncomputable def startRecord := (⟨𝟙 (liftedDecode a), HomotopyEquivalence.ofIso (Iso.refl _)⟩ :
  Σ f : liftedDecode a ⟶ liftedDecode a, HomotopyEquivalence f)
noncomputable def finishRecord := (⟨pathToMap (homogeneousRefl (term a)), pathToEquivalence (homogeneousRefl (term a))⟩ :
  Σ f : liftedDecode a ⟶ liftedDecode a, HomotopyEquivalence f)
theorem startRecord_reindex : RecoveryEquivalenceWitness.reindexRecord (startRecord a) σ = startRecord (σ ≫ a) :=
  Sigma.ext rfl (heq_of_eq (HomotopyEquivalence.ofIso_reindex (Iso.refl (liftedDecode a)) σ))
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
end SquareKit.Cubical.Presheaf.SeedActualPrefix

namespace SquareKit.Cubical.Presheaf.SeedActualPrefix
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
end SquareKit.Cubical.Presheaf.SeedActualPrefix
namespace SquareKit.Cubical.Presheaf.SeedActualPrefix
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
end SquareKit.Cubical.Presheaf.SeedActualPrefix
namespace SquareKit.Cubical.Presheaf.SeedActualPrefix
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
end SquareKit.Cubical.Presheaf.SeedActualPrefix

end PrefixRecords

section PrefixProjection
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.SeedActualPrefix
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
end SquareKit.Cubical.Presheaf.SeedActualPrefix

end PrefixProjection

section PrefixForm
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.SeedActualPrefix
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
end SquareKit.Cubical.Presheaf.SeedActualPrefix

end PrefixForm

section HigherMap
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.SeedActualPrefix
open CategoryTheory
universe u
variable {Ξ : Context.{u+1}} {C D : Family Ξ} (f : C ⟶ D) {z w : Term C}
noncomputable def mapHigher (p q : Term (homogeneousPath C z w)) (H : Term (homogeneousPath _ p q)) :
    Term (homogeneousPath _ (homogeneousPathMap f p) (homogeneousPathMap f q)) := by
  let h := homogeneousPathMap (HomotopyLevels.pathMap f z w) H
  exact pathLam (pathApp h)
    ((pathApp_zero h).trans (StructureIdentity.Coherence.Coded.pathMap_eq f p))
    ((pathApp_one h).trans (StructureIdentity.Coherence.Coded.pathMap_eq f q))
end SquareKit.Cubical.Presheaf.SeedActualPrefix

end HigherMap

section MapSquare
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.SeedActualPrefix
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
end SquareKit.Cubical.Presheaf.SeedActualPrefix

end MapSquare

section MapReindex
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.SeedActualPrefix
open CategoryTheory
universe u
variable {Γ Δ : Context.{u+1}} {A B : Family Γ} {C D : Family Δ}
theorem reindexSquare (σ : Δ ⟶ Γ) (f : A ⟶ B) (j : reindex B σ ⟶ D)
    (i : reindex A σ ⟶ C) (g : C ⟶ D)
    (h : Functor.whiskerLeft σ.mapElements f ≫ j = i ≫ g)
    {x y : Term A} (p : Term (homogeneousPath A x y)) :
    HEq (homogeneousPathMap j (homogeneousReindex (homogeneousPathMap f p) σ))
      (homogeneousPathMap g (homogeneousPathMap i (homogeneousReindex p σ))) := by
  rw [homogeneousPathMap_reindex]
  exact mapSquare _ _ _ _ h _
end SquareKit.Cubical.Presheaf.SeedActualPrefix

end MapReindex

section BodyMaps
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.SeedActualPrefix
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
  exact congrArg (fun t => t.reindex (liftSub (interval Γ) σ)) h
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
end SquareKit.Cubical.Presheaf.SeedActualPrefix

end BodyMaps

section PrefixBodyDirect
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.SeedActualPrefix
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
  exact (transportPrefix_retag a a (𝟙 _) (HomotopyEquivalence.ofIso (Iso.refl _))
    (homogeneousRefl (term a)) (SeedTransport.identityInput a)).symm
end SquareKit.Cubical.Presheaf.SeedActualPrefix

end PrefixBodyDirect

section PrefixBody
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

namespace SquareKit.Cubical.Presheaf.SeedActualPrefix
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
end SquareKit.Cubical.Presheaf.SeedActualPrefix
namespace SquareKit.Cubical.Presheaf.SeedActualPrefix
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
end SquareKit.Cubical.Presheaf.SeedActualPrefix

end PrefixBody

section MappedRetag
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.SeedActualPrefix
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
end SquareKit.Cubical.Presheaf.SeedActualPrefix

end MappedRetag

section PrefixMapCore
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.SeedActualPrefix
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
end SquareKit.Cubical.Presheaf.SeedActualPrefix

end PrefixMapCore

section PrefixFormMap
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.SeedActualPrefix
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
end SquareKit.Cubical.Presheaf.SeedActualPrefix

end PrefixFormMap

section PrefixMap
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.SeedActualPrefix
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
attribute [local irreducible] EquivalencePaths.ofHomotopy SeedTransport.identityInput pathToMap pathToEquivalence NativeDecode.filling HomotopyEquivalence.ofIso homogeneousPathMap equivToPath ua
 theorem prefixMap_fresh : Term.map (prefixMap a) (fresh a) = SeedUaChain.identityPrefix a := by
  exact transportPrefixMap_at a a (𝟙 _) (HomotopyEquivalence.ofIso (Iso.refl _))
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
end SquareKit.Cubical.Presheaf.SeedActualPrefix

end PrefixMap

section ConcatRetag
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.SeedActualPrefix
open CategoryTheory
universe u
variable {Γ : Context.{u+1}} {C : Family Γ} (F : Filling C) (hF : F.Lawful)
  {x y z x' y' z' : Term C}
 theorem concat_retag (p : Term (homogeneousPath C x y)) (q : Term (homogeneousPath C y z))
    (hx : x = x') (hy : y = y') (hz : z = z') :
    retag (homogeneousConcat F hF p q) hx hz =
      homogeneousConcat F hF (retag p hx hy) (retag q hy hz) := by
  cases hx
  cases hy
  cases hz
  exact (eq_of_heq (retag_heq (homogeneousConcat F hF p q) rfl rfl)).trans
    (congrArg₂ (fun r s => homogeneousConcat F hF r s)
      (eq_of_heq (retag_heq p rfl rfl)).symm (eq_of_heq (retag_heq q rfl rfl)).symm)
end SquareKit.Cubical.Presheaf.SeedActualPrefix

end ConcatRetag

section ConcatHigher
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.SeedActualPrefix
open CategoryTheory
universe u
variable {Γ : Context.{u+1}} {C : Family Γ} (F : Filling C) (hF : F.Lawful)
  {x y z : Term C}
noncomputable def concatHigher {p p' : Term (homogeneousPath C x y)}
    {q q' : Term (homogeneousPath C y z)}
    (H : Term (homogeneousPath _ p p')) (K : Term (homogeneousPath _ q q')) :
    Term (homogeneousPath _ (homogeneousConcat F hF p q) (homogeneousConcat F hF p' q')) :=
  homogeneousConcat
    (pathFilling (F.reindex (projection (interval Γ))) (hF.reindex _) x z)
    (pathFilling_lawful (F.reindex (projection (interval Γ))) (hF.reindex _) x z)
    (NativeWhiskering.right F hF H q) (NativeWhiskering.left F hF p' K)
end SquareKit.Cubical.Presheaf.SeedActualPrefix

end ConcatHigher
