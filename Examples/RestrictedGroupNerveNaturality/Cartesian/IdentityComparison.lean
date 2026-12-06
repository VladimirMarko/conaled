import Examples.RestrictedGroupNerveNaturality.Cartesian.PreservationExtension
import SquareKit.Internal.Cubical.CartesianNativePathWhiskering
import SquareKit.Internal.Cubical.CartesianNativeStructureCoherence

/- ReverseHigher -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryIdentityLoop
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ : Context.{u}} {C : Family Γ} (F : Filling C) (hF : F.Lawful) (x y : Term C)
noncomputable def genericPath :
    Term (homogeneousPath (reindex C (projection (homogeneousPath C x y)))
      (Term.reindex x (projection (homogeneousPath C x y))) (Term.reindex y (projection (homogeneousPath C x y)))) :=
  Term.map (homogeneousReindexIso C x y (projection (homogeneousPath C x y))).hom
    (generic (homogeneousPath C x y))
noncomputable def reverseSection : Term (reindex (homogeneousPath C y x) (projection (homogeneousPath C x y))) :=
  Term.map (homogeneousReindexIso C y x (projection (homogeneousPath C x y))).inv
    (homogeneousReverse (F.reindex (projection (homogeneousPath C x y))) (hF.reindex _) (genericPath x y))
noncomputable def reverseMap : homogeneousPath C x y ⟶ homogeneousPath C y x :=
  IntervalTransport.mapOfSection (reverseSection F hF x y)
theorem reverseMap_beta (p : Term (homogeneousPath C x y)) :
    Term.map (reverseMap F hF x y) p = homogeneousReverse F hF p := by
  change Term.reindex (reverseSection F hF x y) (pair (𝟙 Γ) p) = _
  change Term.reindex (NativeWhiskering.unreindex _
    (homogeneousReverse _ _ (genericPath x y))) (pair (𝟙 Γ) p) = _
  rw [NativeWhiskering.unreindex_reindex, StructureIdentity.Coherence.reverse_reindex]
  exact NativeWhiskering.unreindex_id (homogeneousReverse F hF p)
noncomputable def reverseHigher {p q : Term (homogeneousPath C x y)}
    (H : Term (homogeneousPath _ p q)) :
    Term (homogeneousPath _ (homogeneousReverse F hF p) (homogeneousReverse F hF q)) := by
  let h := homogeneousPathMap (reverseMap F hF x y) H
  exact pathLam (pathApp h) ((pathApp_zero h).trans (reverseMap_beta F hF x y p))
    ((pathApp_one h).trans (reverseMap_beta F hF x y q))
end SquareKit.Cubical.Cartesian.RecoveryIdentityLoop
end

/- UaChain -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.SeedTransport
open CategoryTheory SmallUniverse SmallUniverse.NativeUnivalence
universe u
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u})
noncomputable def identityInput := by
  let π := projection (liftedDecode a)
  let p := homogeneousRefl (term a)
  let h := reflexiveTransportPath (π ≫ a) (generic (liftedDecode a))
  exact pathLam (pathApp h) (pathApp_zero h)
    ((pathApp_one h).trans (congrArg (fun k => Term.map k (generic (liftedDecode a))) (pathToMap_reindex p π).symm))
attribute [local irreducible] uaOfTransportHomotopy
theorem uaIdentity_factor : uaIdentity a =
    uaOfTransportHomotopy a a (𝟙 _) (HomotopyEquivalence.ofIso (Iso.refl _) (NativeDecode.filling a) (NativeDecode.filling_lawful a))
      (homogeneousRefl (term a)) (identityInput a) := rfl
end SquareKit.Cubical.Cartesian.SeedTransport
namespace SquareKit.Cubical.Cartesian.SeedUaChain
open CategoryTheory SmallUniverse SmallUniverse.NativeUnivalence
universe u
variable {Γ : Context.{u+1}} (a b : Γ ⟶ smallFamilyCodes.{u})
  (f : liftedDecode a ⟶ liftedDecode b) (E : HomotopyEquivalence f)
  (p : Term (paths a b))
  (H : Term (homogeneousPath (reindex (liftedDecode b) (projection (liftedDecode a)))
    (Term.map (Functor.whiskerLeft (projection (liftedDecode a)).mapElements f) (generic (liftedDecode a)))
    (Term.map (Functor.whiskerLeft (projection (liftedDecode a)).mapElements (pathToMap p)) (generic (liftedDecode a)))))
noncomputable def transportPrefix : Term (homogeneousPath (paths a b) (ua a b f E)
    (Term.map (equivToPath a b) (Term.map (pathToEquiv a b) p))) := by
  let c := EquivalencePaths.ofHomotopy f (pathToMap p) H
    (NativeDecode.filling a) (NativeDecode.filling_lawful a)
    (NativeDecode.filling b) (NativeDecode.filling_lawful b) E (pathToEquivalence p)
  let q := homogeneousPathMap (equivToPath a b) c
  exact pathLam (pathApp q) ((pathApp_zero q).trans (equivToPath_beta f E))
    ((pathApp_one q).trans (congrArg (Term.map (equivToPath a b)) (pathToEquiv_beta p)))
attribute [local irreducible] homogeneousConcat leftInverseAt EquivalencePaths.ofHomotopy
theorem uaOfTransport_factor : uaOfTransportHomotopy a b f E p H =
    homogeneousConcat (pathsFilling a b) (pathsFilling_lawful a b)
      (transportPrefix a b f E p H) (leftInverseAt a b p) := rfl
noncomputable def identityPrefix := transportPrefix a a (𝟙 _) (HomotopyEquivalence.ofIso (Iso.refl _) (NativeDecode.filling a) (NativeDecode.filling_lawful a))
  (homogeneousRefl (term a)) (SeedTransport.identityInput a)
theorem uaIdentity_concat : uaIdentity a = homogeneousConcat (pathsFilling a a) (pathsFilling_lawful a a)
    (identityPrefix a) (leftInverseAt a a (homogeneousRefl (term a))) := rfl
end SquareKit.Cubical.Cartesian.SeedUaChain
end

/- IdentityInput -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.SeedTransport
open CategoryTheory SmallUniverse SmallUniverse.NativeUnivalence
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
theorem reflexiveTransport_body_reindex (x : Term (liftedDecode a)) :
    pathApp (reflexiveTransportPath (σ ≫ a) (Term.reindex x σ)) =
      Term.reindex (pathApp (reflexiveTransportPath a x)) (liftSub (interval Γ) σ) := by
  exact IntervalTransport.line_reindex
    (NativeDecode.filling (codeOfPath (homogeneousRefl (term a))))
    (NativeDecode.filling_lawful _) (endpoint Γ false) (𝟙 Γ)
    (Term.convert (decode_zero (homogeneousRefl (term a))).symm x) σ
attribute [local irreducible] reflexiveTransportPath
theorem identityInput_body : pathApp (identityInput a) =
    pathApp (reflexiveTransportPath (projection (liftedDecode a) ≫ a) (generic (liftedDecode a))) := rfl
attribute [local irreducible] identityInput
theorem identityInput_body_reindex :
    pathApp (identityInput (σ ≫ a)) =
      Term.reindex (pathApp (identityInput a))
        (liftSub (interval (total (liftedDecode a))) (liftSub (liftedDecode a) σ)) := by
  rw [identityInput_body, identityInput_body]
  exact reflexiveTransport_body_reindex (projection (liftedDecode a) ≫ a)
    (liftSub (liftedDecode a) σ) (generic (liftedDecode a))
end SquareKit.Cubical.Cartesian.SeedTransport
end

/- Squares -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.SeedActualPrefix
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
end SquareKit.Cubical.Cartesian.SeedActualPrefix
namespace SquareKit.Cubical.Cartesian.SeedActualPrefix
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
end SquareKit.Cubical.Cartesian.SeedActualPrefix
namespace SquareKit.Cubical.Cartesian.SeedActualPrefix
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
  exact congrArg (fun k => Term.map k (Term.reindex p σ)) hs
end SquareKit.Cubical.Cartesian.SeedActualPrefix
end

/- Comparison -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.SmallUniverse.NativeUnivalence
open CategoryTheory
universe u
variable {Γ Δ Θ : Context.{u+1}} {a b : Γ ⟶ smallFamilyCodes.{u}}
  {p q : Term (paths a b)}

def nativePathReindex (a b : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ) :
    reindex (paths a b) σ ⟶ paths (σ ≫ a) (σ ≫ b) :=
  pathReindex (reindex (family Γ) (projection (interval Γ))) (term a) (term b) σ

/-- Substitute a native two-path using the actual inner path-family map. -/
def reindexComparison (H : Term (homogeneousPath (paths a b) p q)) (σ : Δ ⟶ Γ) :
    Term (homogeneousPath (paths (σ ≫ a) (σ ≫ b)) (reindexPath p σ) (reindexPath q σ)) :=
  homogeneousPathMap (nativePathReindex a b σ) (homogeneousReindex H σ)

theorem reindexComparison_comp (H : Term (homogeneousPath (paths a b) p q))
    (σ : Δ ⟶ Γ) (τ : Θ ⟶ Δ) :
    reindexComparison (reindexComparison H σ) τ = reindexComparison H (τ ≫ σ) := rfl

/-- Change endpoint presentations while retaining the actual comparison body. -/
def relabelComparison {p' q' : Term (paths a b)}
    (H : Term (homogeneousPath (paths a b) p q)) (hp : p = p') (hq : q = q') :
    Term (homogeneousPath (paths a b) p' q') :=
  pathLam (pathApp H) ((pathApp_zero H).trans hp) ((pathApp_one H).trans hq)

end SquareKit.Cubical.Cartesian.SmallUniverse.NativeUnivalence
end

/- PathFamilyReindex -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.SeedUaChain
open CategoryTheory SmallUniverse SmallUniverse.NativeUnivalence
universe u
variable {Γ Δ : Context.{u+1}} (a b : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
def pathIso : reindex (paths a b) σ ≅ paths (σ ≫ a) (σ ≫ b) :=
  pathReindexIso (reindex (family Γ) (projection (interval Γ))) (term a) (term b) σ
theorem pathsFilling_reindex : ((pathsFilling a b).reindex σ).transport (pathIso a b σ) =
    pathsFilling (σ ≫ a) (σ ≫ b) :=
  pathFilling_reindex_iso (filling (total (interval Γ))) (filling_lawful _) (term a) (term b) σ
end SquareKit.Cubical.Cartesian.SeedUaChain
end

/- SquareTransport -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.NativeSquare
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ} (e : A ≅ B) (F : Filling A)
  (ε : Bool) (l r base : Term (intervalCoefficient A))
  (h₀ : Term.reindex base (endpointSub Γ false) = Term.reindex l (endpointSub Γ ε))
  (h₁ : Term.reindex base (endpointSub Γ true) = Term.reindex r (endpointSub Γ ε))
  (h₀' : Term.reindex (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements e.hom) base) (endpointSub Γ false) =
    Term.reindex (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements e.hom) l) (endpointSub Γ ε))
  (h₁' : Term.reindex (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements e.hom) base) (endpointSub Γ true) =
    Term.reindex (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements e.hom) r) (endpointSub Γ ε))
theorem box_map :
    box ε (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements e.hom) l)
      (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements e.hom) r)
      (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements e.hom) base) h₀' h₁' =
    (box ε l r base h₀ h₁).map (Functor.whiskerLeft (squareBase Γ).mapElements e.hom) := by
  apply OpenBox.ext
  · apply PartialSection.ext
    intro x hx
    classical
    change (if _ then _ else _) = e.hom.app _ (if _ then _ else _)
    split <;> rfl
  · rfl
theorem fill_transport :
    fill (F.transport e) ε
      (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements e.hom) l)
      (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements e.hom) r)
      (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements e.hom) base) h₀' h₁' =
    Term.map (Functor.whiskerLeft (squareBase Γ).mapElements e.hom) (fill F ε l r base h₀ h₁) := by
  unfold fill
  rw [box_map e ε l r base h₀ h₁ h₀' h₁']
  exact IntervalTransport.filling_transport_map F e _ _ _ _
end SquareKit.Cubical.Cartesian.NativeSquare
end

/- PathOperationsTransport -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ} (e : A ≅ B) (F : Filling A) (hF : F.Lawful)
  {a b c : Term A}
theorem homogeneousReverse_transport (p : Term (homogeneousPath A a b)) :
    homogeneousReverse (F.transport e) (Filling.transport_lawful e F hF)
      (homogeneousPathMap e.hom p) = homogeneousPathMap e.hom (homogeneousReverse F hF p) := by
  apply pathApp_injective
  exact congrArg (fun t => NativeSquare.slice t false)
    (NativeSquare.fill_transport e F true (Term.reindex b (projection (interval Γ)))
      (pathApp p) (Term.reindex b (projection (interval Γ))) rfl (pathApp_one p).symm _ _)
theorem homogeneousConcat_transport (p : Term (homogeneousPath A a b)) (q : Term (homogeneousPath A b c)) :
    homogeneousConcat (F.transport e) (Filling.transport_lawful e F hF)
      (homogeneousPathMap e.hom p) (homogeneousPathMap e.hom q) =
    homogeneousPathMap e.hom (homogeneousConcat F hF p q) := by
  apply pathApp_injective
  exact congrArg (fun t => NativeSquare.slice t true)
    (NativeSquare.fill_transport e F false (Term.reindex a (projection (interval Γ)))
      (pathApp q) (pathApp p) (pathApp_zero p) ((pathApp_one p).trans (pathApp_zero q).symm) _ _)
end SquareKit.Cubical.Cartesian
end

/- ComparisonOperations -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.SeedUaChain
open CategoryTheory SmallUniverse SmallUniverse.NativeUnivalence
universe u
variable {Γ Δ : Context.{u+1}} (a b : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
attribute [local irreducible] homogeneousConcat
theorem concat_filling_eq {Ξ : Context.{u+1}} {C : Family Ξ}
    {F G : Filling C} (h : F = G) (hF : F.Lawful) (hG : G.Lawful)
    {x y z : Term C} (p : Term (homogeneousPath C x y)) (q : Term (homogeneousPath C y z)) :
    homogeneousConcat F hF p q = homogeneousConcat G hG p q := by
  cases h
  rfl
attribute [local irreducible] pathsFilling
variable {p q r : Term (paths a b)}
theorem comparisonConcat_reindex (H : Term (homogeneousPath (paths a b) p q))
    (K : Term (homogeneousPath (paths a b) q r)) :
    reindexComparison (homogeneousConcat (pathsFilling a b) (pathsFilling_lawful a b) H K) σ =
      homogeneousConcat (pathsFilling (σ ≫ a) (σ ≫ b)) (pathsFilling_lawful (σ ≫ a) (σ ≫ b))
        (reindexComparison H σ) (reindexComparison K σ) := by
  let J := pathIso a b σ
  have h₀ := congrArg (homogeneousPathMap J.hom)
    (homogeneousConcat_reindex (pathsFilling a b) (pathsFilling_lawful a b) H K σ)
  have h₁ := homogeneousConcat_transport J ((pathsFilling a b).reindex σ)
    ((pathsFilling_lawful a b).reindex σ) (homogeneousReindex H σ) (homogeneousReindex K σ)
  have hf := pathsFilling_reindex a b σ
  have h₂ := concat_filling_eq hf
    (Filling.transport_lawful J ((pathsFilling a b).reindex σ) ((pathsFilling_lawful a b).reindex σ))
    (pathsFilling_lawful (σ ≫ a) (σ ≫ b)) (reindexComparison H σ) (reindexComparison K σ)
  exact h₀.trans (h₁.symm.trans h₂)
end SquareKit.Cubical.Cartesian.SeedUaChain
end

/- EquivalencePaths -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.SeedEquivalencePaths
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ : Context.{u}} {A B : Family Γ}
  (f g : A ⟶ B)
  (H : Term (homogeneousPath (reindex B (projection A))
    (Term.map (Functor.whiskerLeft (projection A).mapElements f) (generic A))
    (Term.map (Functor.whiskerLeft (projection A).mapElements g) (generic A))))
  (F : Filling A) (hF : F.Lawful) (G : Filling B) (hG : G.Lawful)
  (Ef : HomotopyEquivalence f) (Eg : HomotopyEquivalence g)
def mapPath := pathLam (EquivalencePaths.mapLine f g H)
  (EquivalencePaths.mapLine_zero f g H) (EquivalencePaths.mapLine_one f g H)
theorem ofHomotopy_project :
    homogeneousPathMap (PropositionExtension.first (isEquiv (universalMap A B)))
      (EquivalencePaths.ofHomotopy f g H F hF G hG Ef Eg) = mapPath f g H := by
  apply pathApp_injective
  simp only [homogeneousPathMap, EquivalencePaths.ofHomotopy, mapPath, pathApp_lam]
  rfl
theorem ofHomotopy_project_body :
    pathApp (homogeneousPathMap (PropositionExtension.first (isEquiv (universalMap A B)))
      (EquivalencePaths.ofHomotopy f g H F hF G hG Ef Eg)) = EquivalencePaths.mapLine f g H :=
  (congrArg pathApp (ofHomotopy_project f g H F hF G hG Ef Eg)).trans
    (pathApp_lam (EquivalencePaths.mapLine f g H)
      (EquivalencePaths.mapLine_zero f g H) (EquivalencePaths.mapLine_one f g H))
end SquareKit.Cubical.Cartesian.SeedEquivalencePaths
namespace SquareKit.Cubical.Cartesian.SeedEquivalencePaths
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ : Context.{u+1}} {A B : Family Γ}
  (F : Filling A) (hF : F.Lawful) (G : Filling B) (hG : G.Lawful)
noncomputable def pathsOfEqualMapPaths (z w : Term (equiv A B))
    (p q : Term (homogeneousPath (equiv A B) z w))
    (hp : homogeneousPathMap (PropositionExtension.first (isEquiv (universalMap A B))) p =
      homogeneousPathMap (PropositionExtension.first (isEquiv (universalMap A B))) q) :
    Term (homogeneousPath _ p q) := by
  let W := isEquiv (universalMap A B)
  let M := maps A B
  let K := mapsFilling F hF G
  let hK := mapsFilling_lawful F hF G hG
  let L := isEquivFilling (universalMap A B) (F.reindex (projection M)) (hF.reindex _)
    (G.reindex (projection M)) (hG.reindex _)
  let hL := isEquivFilling_lawful (universalMap A B) (F.reindex (projection M)) (hF.reindex _)
    (G.reindex (projection M)) (hG.reindex _)
  let pW := HomotopyLevels.isEquivIsProp (universalMap A B) (F.reindex (projection M)) (hF.reindex _)
    (G.reindex (projection M)) (hG.reindex _)
  let R := HomotopyLevels.pathMap (PropositionExtension.first W) z w
  let E := PropositionExtension.pathEquivalence W z w pW K hK L hL
  let C := equivFilling F hF G hG
  let hC := equivFilling_lawful F hF G hG
  let P := pathFilling (C.reindex (projection (interval Γ))) (hC.reindex _) z w
  let hP := pathFilling_lawful (C.reindex (projection (interval Γ))) (hC.reindex _) z w
  have he : Term.map R p = Term.map R q := by
    exact (StructureIdentity.Coherence.Coded.pathMap_eq _ _).trans
      (hp.trans (StructureIdentity.Coherence.Coded.pathMap_eq _ _).symm)
  have h : Term (homogeneousPath _ (Term.map R p) (Term.map R q)) := by
    rw [he]
    exact homogeneousRefl _
  exact StructureIdentity.Coherence.reflectPath R E P hP p q h
noncomputable def ofHomotopy_choices (f g : A ⟶ B)
    (H : Term (homogeneousPath (reindex B (projection A))
      (Term.map (Functor.whiskerLeft (projection A).mapElements f) (generic A))
      (Term.map (Functor.whiskerLeft (projection A).mapElements g) (generic A))))
    (F' : Filling A) (hF' : F'.Lawful) (G' : Filling B) (hG' : G'.Lawful)
    (Ef : HomotopyEquivalence f) (Eg : HomotopyEquivalence g) :
    Term (homogeneousPath _ (EquivalencePaths.ofHomotopy f g H F hF G hG Ef Eg)
      (EquivalencePaths.ofHomotopy f g H F' hF' G' hG' Ef Eg)) :=
  pathsOfEqualMapPaths F hF G hG _ _ _ _
    ((ofHomotopy_project f g H F hF G hG Ef Eg).trans
      (ofHomotopy_project f g H F' hF' G' hG' Ef Eg).symm)
end SquareKit.Cubical.Cartesian.SeedEquivalencePaths
namespace SquareKit.Cubical.Cartesian.SeedEquivalencePaths
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ Δ Θ : Context.{u}} (A B : Family Γ) (σ : Δ ⟶ Γ) (τ : Θ ⟶ Δ)
def mapPart {Ξ : Context.{u}} (ρ : Ξ ⟶ Γ) (s : Term (reindex (equiv A B) ρ)) : Term (reindex (maps A B) ρ) :=
  sigmaFst (B := reindex (isEquiv (universalMap A B)) (liftSub (maps A B) ρ)) s
theorem reindexIso_first (s : Term (reindex (equiv A B) (τ ≫ σ))) :
    mapPart (reindex A σ) (reindex B σ) τ (Term.map (Functor.whiskerLeft τ.mapElements (equivReindexIso A B σ).hom) s) =
      Term.map (Functor.whiskerLeft τ.mapElements (RecoveryMapFamilySubstitution.mapsIso (A := A) (B := B) σ).hom) (mapPart A B (τ ≫ σ) s) := by
  let S := equivReindexSections A B (τ ≫ σ)
  let e := S.symm s
  have h := congrArg (mapPart (reindex A σ) (reindex B σ) τ) (equivReindexIso_hom_reindex_sections A B σ τ s)
  have hr : mapReindexSections A B (τ ≫ σ) e.1 = mapPart A B (τ ≫ σ) s :=
    congrArg (mapPart A B (τ ≫ σ)) (S.apply_symm_apply s)
  exact h.trans ((RecoveryMapFamilySubstitution.mapSections_baseChange σ τ e.1).symm.trans
    (congrArg (Term.map (Functor.whiskerLeft τ.mapElements (RecoveryMapFamilySubstitution.mapsIso (A := A) (B := B) σ).hom)) hr))
variable {A B}
theorem mapLine_reindex (f g : A ⟶ B)
    (H : Term (homogeneousPath (reindex B (projection A))
      (Term.map (Functor.whiskerLeft (projection A).mapElements f) (generic A))
      (Term.map (Functor.whiskerLeft (projection A).mapElements g) (generic A)))) :
    Term.map (Functor.whiskerLeft (projection (interval Δ)).mapElements
      (RecoveryMapFamilySubstitution.mapsIso (A := A) (B := B) σ).hom)
      (Term.reindex (EquivalencePaths.mapLine f g H) (liftSub (interval Γ) σ)) =
      EquivalencePaths.mapLine (Functor.whiskerLeft σ.mapElements f) (Functor.whiskerLeft σ.mapElements g)
        (homogeneousReindex H (liftSub A σ)) := by
  apply Term.ext
  intro x
  apply PiElement.ext
  intro y k a
  rfl
end SquareKit.Cubical.Cartesian.SeedEquivalencePaths
namespace SquareKit.Cubical.Cartesian.SeedEquivalencePaths
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ Δ : Context.{u}} {A B : Family Γ} (σ : Δ ⟶ Γ)
  (f g : A ⟶ B)
  (H : Term (homogeneousPath (reindex B (projection A))
    (Term.map (Functor.whiskerLeft (projection A).mapElements f) (generic A))
    (Term.map (Functor.whiskerLeft (projection A).mapElements g) (generic A))))
  (F : Filling A) (hF : F.Lawful) (G : Filling B) (hG : G.Lawful)
  (Ef : HomotopyEquivalence f) (Eg : HomotopyEquivalence g)
theorem ofHomotopy_reindex_project_body :
    pathApp (homogeneousPathMap (PropositionExtension.first (isEquiv (universalMap (reindex A σ) (reindex B σ))))
      (homogeneousPathMap (equivReindexIso A B σ).hom
        (homogeneousReindex (EquivalencePaths.ofHomotopy f g H F hF G hG Ef Eg) σ))) =
      EquivalencePaths.mapLine (Functor.whiskerLeft σ.mapElements f) (Functor.whiskerLeft σ.mapElements g)
        (homogeneousReindex H (liftSub A σ)) := by
  simp only [homogeneousPathMap, pathApp_lam, homogeneousReindex]
  change mapPart (reindex A σ) (reindex B σ) (projection (interval Δ))
    (Term.map (Functor.whiskerLeft (projection (interval Δ)).mapElements (equivReindexIso A B σ).hom)
      (Term.reindex (pathApp (EquivalencePaths.ofHomotopy f g H F hF G hG Ef Eg)) (liftSub (interval Γ) σ))) = _
  rw [reindexIso_first]
  simp only [EquivalencePaths.ofHomotopy, pathApp_lam]
  exact mapLine_reindex σ f g H
end SquareKit.Cubical.Cartesian.SeedEquivalencePaths
namespace SquareKit.Cubical.Cartesian.SeedEquivalencePaths
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ Δ : Context.{u+1}} {A B : Family Γ} (σ : Δ ⟶ Γ)
attribute [local irreducible] EquivalencePaths.ofHomotopy equivReindexIso
theorem equivEndpoint_reindex (f : A ⟶ B) (E : HomotopyEquivalence f) :
    Term.map (equivReindexIso A B σ).hom (Term.reindex (equivSections A B ⟨f,E⟩) σ) =
      equivSections (reindex A σ) (reindex B σ) ⟨Functor.whiskerLeft σ.mapElements f, E.reindex σ⟩ := by
  have h : equivReindexSections A B σ ⟨Functor.whiskerLeft σ.mapElements f, E.reindex σ⟩ =
      Term.reindex (equivSections A B ⟨f,E⟩) σ := by
    exact (equivReindexSections_comp A B (𝟙 Γ) σ f E).symm.trans
      (congrArg (fun t => Term.reindex t σ) (equivReindexSections_id A B f E))
  calc
    Term.map (equivReindexIso A B σ).hom (Term.reindex (equivSections A B ⟨f,E⟩) σ) =
        Term.map (equivReindexIso A B σ).hom (equivReindexSections A B σ
          ⟨Functor.whiskerLeft σ.mapElements f, E.reindex σ⟩) := congrArg (Term.map (equivReindexIso A B σ).hom) h.symm
    _ = _ := equivReindexIso_hom_encode A B σ _ _
variable (f g : A ⟶ B)
  (H : Term (homogeneousPath (reindex B (projection A))
    (Term.map (Functor.whiskerLeft (projection A).mapElements f) (generic A))
    (Term.map (Functor.whiskerLeft (projection A).mapElements g) (generic A))))
  (F : Filling A) (hF : F.Lawful) (G : Filling B) (hG : G.Lawful)
  (Ef : HomotopyEquivalence f) (Eg : HomotopyEquivalence g)
noncomputable def reindexedOfHomotopy :
    Term (homogeneousPath (equiv (reindex A σ) (reindex B σ))
      (equivSections (reindex A σ) (reindex B σ) ⟨Functor.whiskerLeft σ.mapElements f, Ef.reindex σ⟩)
      (equivSections (reindex A σ) (reindex B σ) ⟨Functor.whiskerLeft σ.mapElements g, Eg.reindex σ⟩)) := by
  let p := homogeneousPathMap (equivReindexIso A B σ).hom
    (homogeneousReindex (EquivalencePaths.ofHomotopy f g H F hF G hG Ef Eg) σ)
  exact pathLam (pathApp p) ((pathApp_zero p).trans (equivEndpoint_reindex σ f Ef))
    ((pathApp_one p).trans (equivEndpoint_reindex σ g Eg))
theorem map_relabel_body {Ξ : Context.{u+1}} {C D : Family Ξ} (f : C ⟶ D)
    {a b a' b' : Term C} (p : Term (homogeneousPath C a b)) (ha : a = a') (hb : b = b') :
    pathApp (homogeneousPathMap f (pathLam (pathApp p) ((pathApp_zero p).trans ha) ((pathApp_one p).trans hb))) =
      pathApp (homogeneousPathMap f p) := by
  cases ha
  cases hb
  rw [pathLam_app]
theorem reindexedOfHomotopy_project_body :
    pathApp (homogeneousPathMap (PropositionExtension.first (isEquiv (universalMap (reindex A σ) (reindex B σ))))
      (reindexedOfHomotopy σ f g H F hF G hG Ef Eg)) =
      EquivalencePaths.mapLine (Functor.whiskerLeft σ.mapElements f) (Functor.whiskerLeft σ.mapElements g)
        (homogeneousReindex H (liftSub A σ)) := by
  unfold reindexedOfHomotopy
  rw [map_relabel_body _ _ (equivEndpoint_reindex σ f Ef) (equivEndpoint_reindex σ g Eg)]
  exact ofHomotopy_reindex_project_body σ f g H F hF G hG Ef Eg
attribute [local irreducible] reindexedOfHomotopy
noncomputable def pathsOfEqualMapBodies {Ξ : Context.{u+1}} {C D : Family Ξ}
    (FC : Filling C) (hFC : FC.Lawful) (FD : Filling D) (hFD : FD.Lawful)
    (z w : Term (equiv C D)) (p q : Term (homogeneousPath (equiv C D) z w))
    (h : pathApp (homogeneousPathMap (PropositionExtension.first (isEquiv (universalMap C D))) p) =
      pathApp (homogeneousPathMap (PropositionExtension.first (isEquiv (universalMap C D))) q)) :
    Term (homogeneousPath _ p q) :=
  pathsOfEqualMapPaths FC hFC FD hFD z w p q (pathApp_injective h)
attribute [local irreducible] pathsOfEqualMapPaths pathsOfEqualMapBodies HomotopyEquivalence.reindex
noncomputable def rebuiltOfHomotopy :
    Term (homogeneousPath (equiv (reindex A σ) (reindex B σ))
      (equivSections (reindex A σ) (reindex B σ) ⟨Functor.whiskerLeft σ.mapElements f, Ef.reindex σ⟩)
      (equivSections (reindex A σ) (reindex B σ) ⟨Functor.whiskerLeft σ.mapElements g, Eg.reindex σ⟩)) :=
  EquivalencePaths.ofHomotopy (Functor.whiskerLeft σ.mapElements f) (Functor.whiskerLeft σ.mapElements g)
    (homogeneousReindex H (liftSub A σ)) (F.reindex σ) (hF.reindex σ) (G.reindex σ) (hG.reindex σ)
    (Ef.reindex σ) (Eg.reindex σ)
attribute [local irreducible] rebuiltOfHomotopy
theorem rebuiltOfHomotopy_project_body :
    pathApp (homogeneousPathMap (PropositionExtension.first (isEquiv (universalMap (reindex A σ) (reindex B σ))))
      (rebuiltOfHomotopy σ f g H F hF G hG Ef Eg)) =
      EquivalencePaths.mapLine (Functor.whiskerLeft σ.mapElements f) (Functor.whiskerLeft σ.mapElements g)
        (homogeneousReindex H (liftSub A σ)) := by
  unfold rebuiltOfHomotopy
  exact ofHomotopy_project_body (Functor.whiskerLeft σ.mapElements f) (Functor.whiskerLeft σ.mapElements g)
    (homogeneousReindex H (liftSub A σ)) (F.reindex σ) (hF.reindex σ) (G.reindex σ) (hG.reindex σ)
    (Ef.reindex σ) (Eg.reindex σ)
noncomputable def ofHomotopy_reindex_coherence :
    Term (homogeneousPath _ (reindexedOfHomotopy σ f g H F hF G hG Ef Eg)
      (rebuiltOfHomotopy σ f g H F hF G hG Ef Eg)) :=
  pathsOfEqualMapBodies (F.reindex σ) (hF.reindex σ) (G.reindex σ) (hG.reindex σ) _ _
    (reindexedOfHomotopy σ f g H F hF G hG Ef Eg) (rebuiltOfHomotopy σ f g H F hF G hG Ef Eg)
    ((reindexedOfHomotopy_project_body σ f g H F hF G hG Ef Eg).trans
      (rebuiltOfHomotopy_project_body σ f g H F hF G hG Ef Eg).symm)
end SquareKit.Cubical.Cartesian.SeedEquivalencePaths
end
