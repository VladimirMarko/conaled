import Examples.RestrictedGroupNerveNaturality.Original.IdentityObligation
import Examples.RestrictedGroupNerveNaturality.Original.IdentityPrefix
import Examples.RestrictedGroupNerveNaturality.Original.RightInverse
import Examples.RestrictedGroupNerveNaturality.Original.TriangleTransport

section IdentityConcat
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.SeedActualIdentity
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence SeedActualPrefix
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
attribute [local irreducible] uaIdentity leftInverseAt SeedUaChain.identityPrefix homogeneousConcat
noncomputable def alignedSuffix :=
  retag (reindexComparison (leftInverseAt a a (homogeneousRefl (term a))) σ)
    (roundtrip_reindex a a σ (homogeneousRefl (term a))) rfl
noncomputable def alignedIdentity :=
  retag (reindexComparison (uaIdentity a) σ) (identityUa_reindex a σ) rfl
 theorem alignedIdentity_concat : alignedIdentity a σ =
    homogeneousConcat (pathsFilling (σ ≫ a) (σ ≫ a)) (pathsFilling_lawful (σ ≫ a) (σ ≫ a))
      (alignedPrefix a σ) (alignedSuffix a σ) := by
  have h := congrArg (fun H => reindexComparison H σ) (SeedUaChain.uaIdentity_concat a)
  have c := SeedUaChain.comparisonConcat_reindex a a σ (SeedUaChain.identityPrefix a)
    (leftInverseAt a a (homogeneousRefl (term a)))
  have e := congrArg (fun H => retag H (identityUa_reindex a σ) rfl) (h.trans c)
  exact e.trans (concat_retag (pathsFilling (σ ≫ a) (σ ≫ a)) (pathsFilling_lawful (σ ≫ a) (σ ≫ a))
    (reindexComparison (SeedUaChain.identityPrefix a) σ)
    (reindexComparison (leftInverseAt a a (homogeneousRefl (term a))) σ)
    (identityUa_reindex a σ) (roundtrip_reindex a a σ (homogeneousRefl (term a))) rfl)
end SquareKit.Cubical.Presheaf.SeedActualIdentity

end IdentityConcat

section IdentityCoherence
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.SeedActualIdentity
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence SeedActualPrefix
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
attribute [local irreducible] uaIdentity leftInverseAt SeedUaChain.identityPrefix alignedSuffix
  alignedIdentity actualPrefixCoherence homogeneousConcat
noncomputable def fromSuffix
    (H : Term (homogeneousPath _ (alignedSuffix a σ)
      (leftInverseAt (σ ≫ a) (σ ≫ a) (homogeneousRefl (term (σ ≫ a)))))) :=
  retag (concatHigher (pathsFilling (σ ≫ a) (σ ≫ a)) (pathsFilling_lawful (σ ≫ a) (σ ≫ a))
    (actualPrefixCoherence a σ) H)
    (alignedIdentity_concat a σ).symm (SeedUaChain.uaIdentity_concat (σ ≫ a)).symm
end SquareKit.Cubical.Presheaf.SeedActualIdentity

end IdentityCoherence

section SuffixConditional
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySuffixConditional
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence SeedActualPrefix
open RecoveryChosenTriangle RecoveryChosenTriangleTransport
universe u
variable {Γ Δ : Context.{u+1}} (a b : Γ ⟶ smallFamilyCodes.{u})

noncomputable def equivalencesFilling : Filling (equivalences a b) :=
  equivFilling (NativeDecode.filling a) (NativeDecode.filling_lawful a)
    (NativeDecode.filling b) (NativeDecode.filling_lawful b)
theorem equivalencesFilling_lawful : (equivalencesFilling a b).Lawful :=
  equivFilling_lawful (NativeDecode.filling a) (NativeDecode.filling_lawful a)
    (NativeDecode.filling b) (NativeDecode.filling_lawful b)

theorem leftAt_eq (p : Term (paths a b)) : leftInverseAt a b p =
    chosenAt (univalence a b) (pathsFilling a b) (pathsFilling_lawful a b)
      (equivToPath a b) (rightInverseHomotopy a b) p := rfl
attribute [local irreducible] univalence rightInverseHomotopy leftInverseAt pathsFilling

noncomputable def actualTriangle (p : Term (paths a b)) :
    Term (homogeneousPath _ (homogeneousPathMap (pathToEquiv a b) (leftInverseAt a b p))
      (rightAt (equivToPath a b) (rightInverseHomotopy a b) p)) := by
  rw [leftAt_eq]
  exact triangleAt (univalence a b) (pathsFilling a b) (pathsFilling_lawful a b)
    (equivalencesFilling a b) (equivalencesFilling_lawful a b)
    (equivToPath a b) (rightInverseHomotopy a b) p

variable (σ : Δ ⟶ Γ) (p : Term (paths a b))
noncomputable def alignedLeft :=
  retag (reindexComparison (leftInverseAt a b p) σ) (roundtrip_reindex a b σ p) rfl

theorem alignedLeft_eq : alignedLeft a b σ p =
    retag (homogeneousPathMap
      (pathReindexIso (reindex (family Γ) (projection (interval Γ))) (term a) (term b) σ).hom
      (homogeneousReindex (leftInverseAt a b p) σ)) (roundtrip_reindex a b σ p) rfl := rfl
attribute [local irreducible] actualTriangle alignedLeft

noncomputable def restrictedRight :=
  transportedRight
    (Functor.whiskerLeft σ.mapElements (pathToEquiv a b))
    (equivReindexIso (liftedDecode a) (liftedDecode b) σ).hom
    (pathReindexIso (reindex (family Γ) (projection (interval Γ))) (term a) (term b) σ).hom
    (pathToEquiv (σ ≫ a) (σ ≫ b)) (decodeMap_square a b σ)
    (x := (roundtrip a b p).reindex σ) (y := p.reindex σ)
    (homogeneousReindex (rightAt (equivToPath a b) (rightInverseHomotopy a b) p) σ)
    (roundtrip_reindex a b σ p) rfl

noncomputable def restrictedTriangle :
    Term (homogeneousPath _
      (homogeneousPathMap (pathToEquiv (σ ≫ a) (σ ≫ b)) (alignedLeft a b σ p))
      (restrictedRight a b σ p)) := by
  rw [alignedLeft_eq]
  exact triangle (Functor.whiskerLeft σ.mapElements (pathToEquiv a b))
    (equivReindexIso (liftedDecode a) (liftedDecode b) σ).hom
    (pathReindexIso (reindex (family Γ) (projection (interval Γ))) (term a) (term b) σ).hom
    (pathToEquiv (σ ≫ a) (σ ≫ b)) (decodeMap_square a b σ)
    (homogeneousReindex (leftInverseAt a b p) σ)
    (homogeneousReindex (rightAt (equivToPath a b) (rightInverseHomotopy a b) p) σ)
    (reindexTriangle σ (pathToEquiv a b) (leftInverseAt a b p)
      (rightAt (equivToPath a b) (rightInverseHomotopy a b) p) (actualTriangle a b p))
    (roundtrip_reindex a b σ p) rfl

noncomputable def comparison
    (K : Term (homogeneousPath _ (restrictedRight a b σ p)
      (rightAt (equivToPath (σ ≫ a) (σ ≫ b)) (rightInverseHomotopy (σ ≫ a) (σ ≫ b))
        (reindexPath p σ)))) :
    Term (homogeneousPath _ (alignedLeft a b σ p)
      (leftInverseAt (σ ≫ a) (σ ≫ b) (reindexPath p σ))) := by
  rw [leftAt_eq]
  exact RecoveryChosenTriangle.comparison (univalence (σ ≫ a) (σ ≫ b))
    (pathsFilling (σ ≫ a) (σ ≫ b)) (pathsFilling_lawful (σ ≫ a) (σ ≫ b))
    (equivalencesFilling (σ ≫ a) (σ ≫ b)) (equivalencesFilling_lawful (σ ≫ a) (σ ≫ b))
    (equivToPath (σ ≫ a) (σ ≫ b)) (rightInverseHomotopy (σ ≫ a) (σ ≫ b))
    (reindexPath p σ) (alignedLeft a b σ p)
    (homogeneousConcat
      (pathFilling ((equivalencesFilling (σ ≫ a) (σ ≫ b)).reindex (projection (interval Δ)))
        ((equivalencesFilling_lawful (σ ≫ a) (σ ≫ b)).reindex _) _ _)
      (pathFilling_lawful ((equivalencesFilling (σ ≫ a) (σ ≫ b)).reindex (projection (interval Δ)))
        ((equivalencesFilling_lawful (σ ≫ a) (σ ≫ b)).reindex _) _ _)
      (restrictedTriangle a b σ p) K)
theorem alignedLeft_identity : alignedLeft a a σ (homogeneousRefl (term a)) =
    SeedActualIdentity.alignedSuffix a σ := by
  unfold alignedLeft SeedActualIdentity.alignedSuffix
  rfl

noncomputable def identitySuffix
    (K : Term (homogeneousPath _ (restrictedRight a a σ (homogeneousRefl (term a)))
      (rightAt (equivToPath (σ ≫ a) (σ ≫ a)) (rightInverseHomotopy (σ ≫ a) (σ ≫ a))
        (homogeneousRefl (term (σ ≫ a)))))) :
    Term (homogeneousPath _ (SeedActualIdentity.alignedSuffix a σ)
      (leftInverseAt (σ ≫ a) (σ ≫ a) (homogeneousRefl (term (σ ≫ a))))) := by
  rw [← alignedLeft_identity]
  exact comparison a a σ (homogeneousRefl (term a)) K
end SquareKit.Cubical.Presheaf.RecoverySuffixConditional

end SuffixConditional

section KAssembly
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySuffixK
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence SeedActualPrefix
open RecoveryChosenTriangle RecoverySuffixConditional RecoveryChosenTriangleTransport
universe u
theorem evaluation_iso {Γ Δ : Context.{u+1}} (A B : Family Γ) (σ : Δ ⟶ Γ)
    (t : Term (equiv A B)) :
    Term.map (equivReindexIso A B ((σ ≫ pair (A := equiv A B) (𝟙 Γ) t) ≫ projection (equiv A B))).hom
      ((generic (equiv A B)).reindex (σ ≫ pair (A := equiv A B) (𝟙 Γ) t)) =
    Term.map (equivReindexIso A B σ).hom (t.reindex σ) := rfl

theorem square_section {Γ Δ : Context.{u+1}} {A B : Family Γ} {C D : Family Δ}
    (σ : Δ ⟶ Γ) (f : A ⟶ B) (i : reindex A σ ⟶ C) (j : reindex B σ ⟶ D) (k : C ⟶ D)
    (square : Functor.whiskerLeft σ.mapElements f ≫ j = i ≫ k) (p : Term A) :
    Term.map j ((Term.map f p).reindex σ) = Term.map k (Term.map i (p.reindex σ)) :=
  congrArg (fun m => Term.map m (p.reindex σ)) square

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
    S (retag (homogeneousReverse T) e.symm rfl)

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
      ((generic (equivalences a b)).reindex (σ ≫ evaluation a b p)))
noncomputable def sourceComparison : Term (homogeneousPath _ (sourceLeft a b σ p) (sourceRight a b σ p)) :=
  RecoveryRightInverse.reindexComparison a b (projection (equivalences a b))
    (generic (equivalences a b)) (σ ≫ evaluation a b p)

attribute [local irreducible] rightInverseAt rightInverseHomotopy sourceLeft sourceRight midpoint
attribute [local irreducible] pathToEquiv equivToPath equivReindexIso

theorem source_left_body : pathApp (restrictedRight a b σ p) = pathApp (sourceLeft a b σ p) := by
  unfold restrictedRight transportedRight retag
  rw [pathApp_lam]
  unfold rightAt sourceLeft rightInverseHomotopy evaluation
  rw [homogeneousReindex_comp]
  rfl

theorem section_eq :
    Term.map (equivReindexIso (liftedDecode a) (liftedDecode b)
      ((σ ≫ evaluation a b p) ≫ projection (equivalences a b))).hom
      ((generic (equivalences a b)).reindex (σ ≫ evaluation a b p)) =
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
end SquareKit.Cubical.Presheaf.RecoverySuffixK

end KAssembly

section ActualIdentity
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.SeedActualIdentity
open CategoryTheory SmallUniverse SmallUniverse.NativeUnivalence
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
noncomputable def coherence := fromSuffix a σ (RecoverySuffixK.suffix a σ)
end SquareKit.Cubical.Presheaf.SeedActualIdentity

end ActualIdentity

section IdentityObligation
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.SeedActualIdentity
open CategoryTheory SmallUniverse
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
noncomputable def actualIdentityObligation : Term (SeedProbe.identityCoherenceObligation a σ) := coherence a σ
end SquareKit.Cubical.Presheaf.SeedActualIdentity

end IdentityObligation
