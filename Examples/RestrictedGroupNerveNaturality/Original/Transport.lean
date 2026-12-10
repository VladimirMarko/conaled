import SquareKit.Internal.Cubical.StructureMapNaturality.Substitution

section UaChain
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.SeedTransport
open CategoryTheory SmallUniverse SmallUniverse.NativeUnivalence
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (x : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
theorem identityFilling :
    (NativeDecode.filling (movingTarget (Γ := Γ))).reindex (pair (𝟙 Γ) (term a)) = NativeDecode.filling a := rfl
theorem reflexiveComparison_normalize :
    pathApp (reflexiveTransportComparison a x) =
      pathApp (NativeTransportComposition.identityComparison (NativeDecode.filling a) (NativeDecode.filling_lawful a) x) := rfl
theorem reflexiveComparison_body_reindex :
    pathApp (reflexiveTransportComparison (σ ≫ a) (x.reindex σ)) =
      (pathApp (reflexiveTransportComparison a x)).reindex (liftSub (interval Γ) σ) := by
  exact NativeTransportComposition.sectionComparison_body_reindex
    ((NativeDecode.filling a).reindex (projection (interval Γ)))
    ((NativeDecode.filling_lawful a).reindex _) (x.reindex (projection (interval Γ))) σ
end SquareKit.Cubical.Presheaf.SeedTransport
namespace SquareKit.Cubical.Presheaf.SeedTransport
open CategoryTheory SmallUniverse SmallUniverse.NativeUnivalence
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
noncomputable def identityInput := by
  let π := projection (liftedDecode a)
  let p := homogeneousRefl (term a)
  let h := reflexiveTransportComparison (π ≫ a) (generic (liftedDecode a))
  let q := pathLam (pathApp h)
    ((pathApp_zero h).trans (congrArg (fun k => Term.map k (generic (liftedDecode a))) (pathToMap_reindex p π).symm))
    (pathApp_one h)
  exact homogeneousReverse q
attribute [local irreducible] uaOfTransportHomotopy
-- Factor the actual constructor rather than selecting a new identity witness.
theorem uaIdentity_factor : uaIdentity a =
    uaOfTransportHomotopy a a (𝟙 _) (HomotopyEquivalence.ofIso (Iso.refl _))
      (homogeneousRefl (term a)) (identityInput a) := rfl
theorem identityInput_body : pathApp (identityInput a) =
    (pathApp (reflexiveTransportComparison (projection (liftedDecode a) ≫ a)
      (generic (liftedDecode a)))).reindex (reverseInterval (total (liftedDecode a))) := by
  simp only [identityInput, homogeneousReverse, pathApp_lam]
end SquareKit.Cubical.Presheaf.SeedTransport
namespace SquareKit.Cubical.Presheaf.SeedTransport
open CategoryTheory SmallUniverse SmallUniverse.NativeUnivalence
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
attribute [local irreducible] identityInput reflexiveTransportComparison
theorem identityInput_body_reindex :
    pathApp (identityInput (σ ≫ a)) =
      (pathApp (identityInput a)).reindex
        (liftSub (interval (total (liftedDecode a))) (liftSub (liftedDecode a) σ)) := by
  rw [identityInput_body, identityInput_body]
  have h := reflexiveComparison_body_reindex (projection (liftedDecode a) ≫ a)
    (generic (liftedDecode a)) (liftSub (liftedDecode a) σ)
  exact congrArg (fun t => t.reindex (reverseInterval (total (liftedDecode (σ ≫ a))))) h
theorem identityInput_reindex :
    HEq (homogeneousReindex (identityInput a) (liftSub (liftedDecode a) σ)) (identityInput (σ ≫ a)) :=
  heq_of_pathApp_eq _ _ (identityInput_body_reindex a σ).symm
end SquareKit.Cubical.Presheaf.SeedTransport
namespace SquareKit.Cubical.Presheaf.SeedUaChain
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
noncomputable def identityPrefix := transportPrefix a a (𝟙 _) (HomotopyEquivalence.ofIso (Iso.refl _))
  (homogeneousRefl (term a)) (SeedTransport.identityInput a)
theorem uaIdentity_concat : uaIdentity a = homogeneousConcat (pathsFilling a a) (pathsFilling_lawful a a)
    (identityPrefix a) (leftInverseAt a a (homogeneousRefl (term a))) := rfl
end SquareKit.Cubical.Presheaf.SeedUaChain
namespace SquareKit.Cubical.Presheaf.SeedUaChain
open CategoryTheory SmallUniverse SmallUniverse.NativeUnivalence
universe u
variable {Γ Δ : Context.{u+1}} (a b : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
def pathIso : reindex (paths a b) σ ≅ paths (σ ≫ a) (σ ≫ b) :=
  pathReindexIso (reindex (family Γ) (projection (interval Γ))) (term a) (term b) σ
theorem pathsFilling_reindex : ((pathsFilling a b).reindex σ).transport (pathIso a b σ) =
    pathsFilling (σ ≫ a) (σ ≫ b) :=
  pathFilling_reindex_iso (filling (total (interval Γ))) (filling_lawful _) (term a) (term b) σ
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
end SquareKit.Cubical.Presheaf.SeedUaChain

end UaChain
