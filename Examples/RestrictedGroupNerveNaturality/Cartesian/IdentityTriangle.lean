import Examples.RestrictedGroupNerveNaturality.Cartesian.IdentityComparison
import SquareKit.Internal.Cubical.CartesianNativePathWhiskering
import Examples.RestrictedGroupNerveNaturality.Cartesian.IdentityPrefix
import SquareKit.Internal.Cubical.CartesianPathMapCoherence

/- ConcatRetag -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.SeedActualPrefix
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
end SquareKit.Cubical.Cartesian.SeedActualPrefix
end

/- ConcatHigher -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.SeedActualPrefix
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
end SquareKit.Cubical.Cartesian.SeedActualPrefix
end

/- IdentityConcat -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.SeedActualIdentity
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
end SquareKit.Cubical.Cartesian.SeedActualIdentity
end

/- IdentityCoherence -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.SeedActualIdentity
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
end SquareKit.Cubical.Cartesian.SeedActualIdentity
end

/- ReverseComparison -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.SeedUaChain
open CategoryTheory SmallUniverse SmallUniverse.NativeUnivalence
universe u
variable {Γ Δ : Context.{u+1}} (a b : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
  {p q : Term (paths a b)}
theorem reverse_filling_eq {Ξ : Context.{u+1}} {C : Family Ξ}
    {F G : Filling C} (e : F = G) (hF : F.Lawful) (hG : G.Lawful)
    {x y : Term C} (p : Term (homogeneousPath C x y)) :
    homogeneousReverse F hF p = homogeneousReverse G hG p := by cases e; rfl
attribute [local irreducible] homogeneousReverse pathsFilling
theorem comparisonReverse_reindex (H : Term (homogeneousPath (paths a b) p q)) :
    reindexComparison (homogeneousReverse (pathsFilling a b) (pathsFilling_lawful a b) H) σ =
      homogeneousReverse (pathsFilling (σ ≫ a) (σ ≫ b)) (pathsFilling_lawful (σ ≫ a) (σ ≫ b))
        (reindexComparison H σ) := by
  let J := pathIso a b σ
  have h₀ := congrArg (homogeneousPathMap J.hom)
    (StructureIdentity.Coherence.reverse_reindex (pathsFilling a b) (pathsFilling_lawful a b) H σ)
  have h₁ := homogeneousReverse_transport J ((pathsFilling a b).reindex σ)
    ((pathsFilling_lawful a b).reindex σ) (homogeneousReindex H σ)
  have h₂ := reverse_filling_eq (pathsFilling_reindex a b σ)
    (Filling.transport_lawful J ((pathsFilling a b).reindex σ) ((pathsFilling_lawful a b).reindex σ))
    (pathsFilling_lawful (σ ≫ a) (σ ≫ b)) (reindexComparison H σ)
  exact h₀.trans (h₁.symm.trans h₂)
end SquareKit.Cubical.Cartesian.SeedUaChain
end

/- LoopSeed -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.SeedProbe
open CategoryTheory SmallUniverse SmallUniverse.NativeUnivalence
universe u
attribute [local irreducible] uaIdentity
variable {Γ Δ Θ : Context.{u+1}} {a b : Γ ⟶ smallFamilyCodes.{u}}
    {p q : Term (paths a b)}
noncomputable def reverseRestrict (h : Term (homogeneousPath (paths a b) p q)) (σ : Δ ⟶ Γ) :=
  homogeneousReverse (pathsFilling (σ ≫ a) (σ ≫ b)) (pathsFilling_lawful (σ ≫ a) (σ ≫ b))
    (reindexComparison h σ)
theorem reverseRestrict_comp (h : Term (homogeneousPath (paths a b) p q))
    (σ : Δ ⟶ Γ) (τ : Θ ⟶ Δ) :
    reindexComparison (reverseRestrict h σ) τ = reverseRestrict h (τ ≫ σ) :=
  SeedUaChain.comparisonReverse_reindex (σ ≫ a) (σ ≫ b) τ (reindexComparison h σ)
variable (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ) (τ : Θ ⟶ Δ)
theorem identityLoop_as_reverseRestrict :
    StructuredIdentity.UaComparison.identityLoopReindex a σ = reverseRestrict (uaIdentity a) σ := rfl
theorem identityLoop_comp :
    reindexComparison (StructuredIdentity.UaComparison.identityLoopReindex a σ) τ =
      StructuredIdentity.UaComparison.identityLoopReindex a (τ ≫ σ) := by
  rw [identityLoop_as_reverseRestrict, identityLoop_as_reverseRestrict]
  exact reverseRestrict_comp (uaIdentity a) σ τ
theorem identityUa_reindex :
    reindexPath (StructureIdentity.Native.SIP.identityUa a) σ =
      StructureIdentity.Native.SIP.identityUa (σ ≫ a) := by
  unfold StructureIdentity.Native.SIP.identityUa
  rw [ua_reindex, HomotopyEquivalence.ofIso_reindex]
  rfl
noncomputable def restrictedIdentity :
    Term (homogeneousPath (paths (σ ≫ a) (σ ≫ a))
      (StructureIdentity.Native.SIP.identityUa (σ ≫ a))
      (homogeneousRefl (term (σ ≫ a)))) :=
  relabelComparison (reindexComparison (uaIdentity a) σ) (identityUa_reindex a σ) rfl
noncomputable def identityCoherenceObligation : Family Δ :=
  homogeneousPath _ (restrictedIdentity a σ) (uaIdentity (σ ≫ a))
end SquareKit.Cubical.Cartesian.SeedProbe
end

/- LoopHigher -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryIdentityLoop
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
universe u
variable {Γ Δ : Context.{u+1}} {C : Family Γ} {x y : Term C}
noncomputable def reindexHigher {p q : Term (homogeneousPath C x y)}
    (H : Term (homogeneousPath _ p q)) (σ : Δ ⟶ Γ) :
    Term (homogeneousPath _ (homogeneousReindex p σ) (homogeneousReindex q σ)) :=
  homogeneousPathMap (homogeneousReindexIso C x y σ).hom (homogeneousReindex H σ)
variable {a b : Γ ⟶ smallFamilyCodes.{u}} {p q : Term (paths a b)}
noncomputable def comparisonHigher {h k : Term (homogeneousPath (paths a b) p q)}
    (H : Term (homogeneousPath _ h k)) (σ : Δ ⟶ Γ) :
    Term (homogeneousPath _ (reindexComparison h σ) (reindexComparison k σ)) :=
  SeedActualPrefix.mapHigher (SeedUaChain.pathIso a b σ).hom _ _ (reindexHigher H σ)
noncomputable def reverseComparisonHigher {h k : Term (homogeneousPath (paths a b) p q)}
    (H : Term (homogeneousPath _ h k)) (σ : Δ ⟶ Γ) :=
  reverseHigher (pathsFilling (σ ≫ a) (σ ≫ b)) (pathsFilling_lawful (σ ≫ a) (σ ≫ b)) _ _ (comparisonHigher H σ)
variable {Θ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ) (τ : Θ ⟶ Δ)
noncomputable def alignedOld := homogeneousReverse (pathsFilling (τ ≫ σ ≫ a) (τ ≫ σ ≫ a)) (pathsFilling_lawful (τ ≫ σ ≫ a) (τ ≫ σ ≫ a)) (reindexComparison (SeedProbe.restrictedIdentity a σ) τ)
variable (H : Term (SeedProbe.identityCoherenceObligation a σ))
noncomputable def coherenceCore := reverseComparisonHigher H τ
noncomputable def coherence :
    Term (homogeneousPath _ (alignedOld a σ τ)
      (StructuredIdentity.UaComparison.identityLoopReindex (σ ≫ a) τ)) :=
by
  let h := coherenceCore a σ τ H
  exact pathLam (pathApp h) (pathApp_zero h)
    ((pathApp_one h).trans (SeedProbe.identityLoop_as_reverseRestrict (σ ≫ a) τ).symm)
end SquareKit.Cubical.Cartesian.RecoveryIdentityLoop
end

/- LoopActual -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryIdentityLoop
open CategoryTheory SmallUniverse SmallUniverse.NativeUnivalence
universe u
variable {Ξ Ω : Context.{u+1}} {c d : Ξ ⟶ smallFamilyCodes.{u}}
  {p q p' q' : Term (paths c d)}
theorem relabel_reverse_body (h : Term (homogeneousPath (paths c d) p q))
    (hp : p = p') (hq : q = q') (ρ : Ω ⟶ Ξ) :
    pathApp (homogeneousReverse (pathsFilling (ρ ≫ c) (ρ ≫ d)) (pathsFilling_lawful (ρ ≫ c) (ρ ≫ d)) (reindexComparison (relabelComparison h hp hq) ρ)) =
      pathApp (homogeneousReverse (pathsFilling (ρ ≫ c) (ρ ≫ d)) (pathsFilling_lawful (ρ ≫ c) (ρ ≫ d)) (reindexComparison h ρ)) := by
  cases hp
  cases hq
  rfl
theorem relabel_body (h : Term (homogeneousPath (paths c d) p q))
    (hp : p = p') (hq : q = q') : pathApp (relabelComparison h hp hq) = pathApp h := rfl
variable {Γ Δ Θ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ) (τ : Θ ⟶ Δ)
attribute [local irreducible] uaIdentity
theorem alignedOld_body : pathApp (alignedOld a σ τ) =
    pathApp (StructuredIdentity.UaComparison.identityLoopReindex a (τ ≫ σ)) := by
  have h0 := relabel_reverse_body (reindexComparison (uaIdentity a) σ)
    (SeedProbe.identityUa_reindex a σ) rfl τ
  have h1 := congrArg (fun h => pathApp (homogeneousReverse (pathsFilling (τ ≫ σ ≫ a) (τ ≫ σ ≫ a)) (pathsFilling_lawful (τ ≫ σ ≫ a) (τ ≫ σ ≫ a)) h)) (reindexComparison_comp (uaIdentity a) σ τ)
  have h2 := congrArg pathApp (SeedProbe.identityLoop_as_reverseRestrict a (τ ≫ σ)).symm
  exact h0.trans (h1.trans h2)
noncomputable def alignedActual := relabelComparison
  (StructuredIdentity.UaComparison.identityLoopReindex a (τ ≫ σ)) rfl
  (congrArg (fun p => reindexPath p τ) (SeedProbe.identityUa_reindex a σ))
theorem alignedActual_eq : alignedActual a σ τ = alignedOld a σ τ := by
  apply pathApp_injective
  exact (relabel_body (StructuredIdentity.UaComparison.identityLoopReindex a (τ ≫ σ)) rfl
    (congrArg (fun p => reindexPath p τ) (SeedProbe.identityUa_reindex a σ))).trans
    (alignedOld_body a σ τ).symm
noncomputable def actualCoherence (H : Term (SeedProbe.identityCoherenceObligation a σ)) :
    Term (homogeneousPath _ (alignedActual a σ τ)
      (StructuredIdentity.UaComparison.identityLoopReindex (σ ≫ a) τ)) := by
  let h := coherence a σ τ H
  exact pathLam (pathApp h) ((pathApp_zero h).trans (alignedActual_eq a σ τ).symm) (pathApp_one h)
end SquareKit.Cubical.Cartesian.RecoveryIdentityLoop
end

/- ReversedComparison -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryIdentityLoop
open CategoryTheory
universe u
variable {Γ : Context.{u+1}} {A B : Family Γ} (f : A ⟶ B)
  (FA : Filling A) (hFA : FA.Lawful) (FB : Filling B) (hFB : FB.Lawful)
  {x y : Term A} (p : Term (homogeneousPath A x y))
  (q : Term (homogeneousPath B (Term.map f x) (Term.map f y)))
  (H : Term (homogeneousPath _ (homogeneousPathMap f p) q))
noncomputable def mappedReverseComparison :
    Term (homogeneousPath _ (homogeneousPathMap f (homogeneousReverse FA hFA p))
      (homogeneousReverse FB hFB q)) :=
  homogeneousConcat
    (pathFilling (FB.reindex (projection (interval Γ))) (hFB.reindex _) _ _)
    (pathFilling_lawful (FB.reindex (projection (interval Γ))) (hFB.reindex _) _ _)
    (PathMapCoherence.reverse FA hFA FB hFB f p)
    (reverseHigher FB hFB _ _ H)
end SquareKit.Cubical.Cartesian.RecoveryIdentityLoop
end

/- ChosenTriangleComparison -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryChosenTriangle
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ : Context.{u+1}} {A B : Family Γ} {f : A ⟶ B}
  (E : HomotopyEquivalence f) (FA : Filling A) (hFA : FA.Lawful)
  (FB : Filling B) (hFB : FB.Lawful) (g : B ⟶ A)
  (h : Term (homogeneousPath (reindex B (projection B))
    (Term.map (Functor.whiskerLeft (projection B).mapElements f)
      (Term.map (Functor.whiskerLeft (projection B).mapElements g) (generic B))) (generic B)))
  (x : Term A)
noncomputable def chosenAt := homogeneousReindex (E.chosenLeftInverse FA hFA g h) (pair (𝟙 Γ) x)
def rightAt := homogeneousReindex h (pair (𝟙 Γ) (Term.map f x))
noncomputable def triangleAt :
    Term (homogeneousPath (homogeneousPath B (Term.map f (Term.map g (Term.map f x))) (Term.map f x))
      (homogeneousPathMap f (chosenAt E FA hFA g h x)) (rightAt g h x)) := by
  let τ := pair (𝟙 Γ) x
  let π := projection A
  let f' := Functor.whiskerLeft π.mapElements f
  let g' := Functor.whiskerLeft π.mapElements g
  let y := Term.map f' (generic A)
  let J := homogeneousReindexIso (reindex B π) (Term.map f' (Term.map g' y)) y τ
  exact homogeneousPathMap J.hom (homogeneousReindex (NativeChosenLeftTriangle.triangle E FA hFA FB hFB g h) τ)
noncomputable def comparison (p : Term (homogeneousPath A (Term.map g (Term.map f x)) x))
    (H : Term (homogeneousPath (homogeneousPath B (Term.map f (Term.map g (Term.map f x))) (Term.map f x))
      (homogeneousPathMap f p) (rightAt g h x))) :
    Term (homogeneousPath (homogeneousPath A (Term.map g (Term.map f x)) x)
      p (chosenAt E FA hFA g h x)) := by
  let y := Term.map g (Term.map f x)
  let F := pathFilling (FA.reindex (projection (interval Γ))) (hFA.reindex _) y x
  let hF := pathFilling_lawful (FA.reindex (projection (interval Γ))) (hFA.reindex _) y x
  let G := pathFilling (FB.reindex (projection (interval Γ))) (hFB.reindex _) (Term.map f y) (Term.map f x)
  let hG := pathFilling_lawful (FB.reindex (projection (interval Γ))) (hFB.reindex _) (Term.map f y) (Term.map f x)
  let Q := homogeneousConcat G hG H (homogeneousReverse G hG (triangleAt E FA hFA FB hFB g h x))
  apply StructureIdentity.Coherence.reflectPath (HomotopyLevels.pathMap f y x)
    (HomotopyLevels.pathMapEquivalence f E FA hFA FB hFB y x) F hF p (chosenAt E FA hFA g h x)
  exact Term.map (PathMapCoherence.endpointIso
    (StructureIdentity.Coherence.Coded.pathMap_eq f p).symm (StructureIdentity.Coherence.Coded.pathMap_eq f (chosenAt E FA hFA g h x)).symm).hom Q
end SquareKit.Cubical.Cartesian.RecoveryChosenTriangle
end

/- ChosenTriangleTransport -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryChosenTriangleTransport
open CategoryTheory EquivalenceFamilies SeedActualPrefix
universe u
variable {Γ : Context.{u+1}} {A B C D : Family Γ}

theorem endpoint (f : A ⟶ B) (j : B ⟶ D) (i : A ⟶ C) (k : C ⟶ D)
    (square : f ≫ j = i ≫ k) (x : Term A) (x' : Term C) (hx : Term.map i x = x') :
    Term.map j (Term.map f x) = Term.map k x' :=
  (congrArg (fun m => Term.map m x) square).trans (congrArg (Term.map k) hx)

variable (f : A ⟶ B) (j : B ⟶ D) (i : A ⟶ C) (k : C ⟶ D)
  (square : f ≫ j = i ≫ k)
  {x y : Term A} (p : Term (homogeneousPath A x y))
  (q : Term (homogeneousPath B (Term.map f x) (Term.map f y)))
  (H : Term (homogeneousPath _ (homogeneousPathMap f p) q))
  {x' y' : Term C} (hx : Term.map i x = x') (hy : Term.map i y = y')

def transportedRight : Term (homogeneousPath D (Term.map k x') (Term.map k y')) :=
  retag (homogeneousPathMap j q) (endpoint f j i k square x x' hx)
    (endpoint f j i k square y y' hy)

noncomputable def triangle :
    Term (homogeneousPath _ (homogeneousPathMap k (retag (homogeneousPathMap i p) hx hy))
      (transportedRight f j i k square q hx hy)) := by
  let hp := endpoint f j i k square x x' hx
  let hq := endpoint f j i k square y y' hy
  let P := homogeneousPathMap j (homogeneousPathMap f p)
  let Q := homogeneousPathMap j q
  let H₀ := mapHigher j (homogeneousPathMap f p) q H
  let H₁ := retagHigherRight P Q (retag Q hp hq) hp hq (retag_heq Q hp hq).symm H₀
  have hmap : HEq (homogeneousPathMap k (retag (homogeneousPathMap i p) hx hy))
      (homogeneousPathMap k (homogeneousPathMap i p)) :=
    heq_of_pathApp_eq _ _ (SeedEquivalencePaths.map_relabel_body k (homogeneousPathMap i p) hx hy)
  have he : retag P hp hq = homogeneousPathMap k (retag (homogeneousPathMap i p) hx hy) :=
    eq_of_heq ((retag_heq P hp hq).trans ((mapSquare f j i k square p).trans hmap.symm))
  exact pathLam (pathApp H₁) ((pathApp_zero H₁).trans he) (pathApp_one H₁)

end SquareKit.Cubical.Cartesian.RecoveryChosenTriangleTransport
namespace SquareKit.Cubical.Cartesian.RecoveryChosenTriangleTransport
open CategoryTheory EquivalenceFamilies SeedActualPrefix RecoveryChosenTriangle
universe u
variable {Γ : Context.{u+1}} {A B C D : Family Γ}
  {f : A ⟶ B} (E : HomotopyEquivalence f)
  (FA : Filling A) (hFA : FA.Lawful) (FB : Filling B) (hFB : FB.Lawful)
  (g : B ⟶ A)
  (h : Term (homogeneousPath (reindex B (projection B))
    (Term.map (Functor.whiskerLeft (projection B).mapElements f)
      (Term.map (Functor.whiskerLeft (projection B).mapElements g) (generic B))) (generic B)))
  (x : Term A)
  (i : A ≅ C) (j : B ≅ D) {k : C ⟶ D} (E' : HomotopyEquivalence k)
  (square : f ≫ j.hom = i.hom ≫ k)
  (FC : Filling C) (hFC : FC.Lawful) (FD : Filling D) (hFD : FD.Lawful)
  (g' : D ⟶ C)
  (h' : Term (homogeneousPath (reindex D (projection D))
    (Term.map (Functor.whiskerLeft (projection D).mapElements k)
      (Term.map (Functor.whiskerLeft (projection D).mapElements g') (generic D))) (generic D)))
  (x' : Term C) (hx : Term.map i.hom x = x')
  (hy : Term.map i.hom (Term.map g (Term.map f x)) = Term.map g' (Term.map k x'))

noncomputable def transportedChosen := retag (homogeneousPathMap i.hom (chosenAt E FA hFA g h x)) hy hx

noncomputable def chosenComparison
    (K : Term (homogeneousPath _
      (transportedRight f j.hom i.hom k square (x := Term.map g (Term.map f x)) (y := x) (rightAt g h x) hy hx)
      (rightAt g' h' x'))) :
    Term (homogeneousPath _ (transportedChosen E FA hFA g h x i g' x' hx hy)
      (chosenAt E' FC hFC g' h' x')) := by
  let T := triangle f j.hom i.hom k square (chosenAt E FA hFA g h x) (rightAt g h x)
    (triangleAt E FA hFA FB hFB g h x) hy hx
  let F := pathFilling (FD.reindex (projection (interval Γ))) (hFD.reindex _)
    (Term.map k (Term.map g' (Term.map k x'))) (Term.map k x')
  let hF := pathFilling_lawful (FD.reindex (projection (interval Γ))) (hFD.reindex _)
    (Term.map k (Term.map g' (Term.map k x'))) (Term.map k x')
  exact RecoveryChosenTriangle.comparison E' FC hFC FD hFD g' h' x'
    (transportedChosen E FA hFA g h x i g' x' hx hy) (homogeneousConcat F hF T K)
end SquareKit.Cubical.Cartesian.RecoveryChosenTriangleTransport

namespace SquareKit.Cubical.Cartesian.RecoveryChosenTriangleTransport
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ Δ : Context.{u+1}} {A B : Family Γ}
  (σ : Δ ⟶ Γ) (f : A ⟶ B) {x y : Term A}
  (p : Term (homogeneousPath A x y))
  (q : Term (homogeneousPath B (Term.map f x) (Term.map f y)))
  (H : Term (homogeneousPath _ (homogeneousPathMap f p) q))

noncomputable def reindexTriangle :
    Term (homogeneousPath _
      (homogeneousPathMap (Functor.whiskerLeft σ.mapElements f) (homogeneousReindex p σ))
      (homogeneousReindex q σ)) := by
  let J := homogeneousReindexIso B (Term.map f x) (Term.map f y) σ
  let R := homogeneousPathMap J.hom (homogeneousReindex H σ)
  have hleft : Term.map J.hom (Term.reindex (homogeneousPathMap f p) σ) =
      homogeneousPathMap (Functor.whiskerLeft σ.mapElements f) (homogeneousReindex p σ) := by
    apply pathApp_injective
    rfl
  have hright : Term.map J.hom (Term.reindex q σ) = homogeneousReindex q σ := by
    apply pathApp_injective
    rfl
  exact pathLam (pathApp R) ((pathApp_zero R).trans hleft) ((pathApp_one R).trans hright)
end SquareKit.Cubical.Cartesian.RecoveryChosenTriangleTransport
end

/- SuffixConditional -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySuffixConditional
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
    (x := Term.reindex (roundtrip a b p) σ) (y := Term.reindex p σ)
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

attribute [local irreducible] restrictedTriangle rightAt transportedRight
noncomputable def comparison
    (K : Term (homogeneousPath _ (restrictedRight a b σ p)
      (rightAt (equivToPath (σ ≫ a) (σ ≫ b)) (rightInverseHomotopy (σ ≫ a) (σ ≫ b))
        (reindexPath p σ)))) :
    Term (homogeneousPath _ (alignedLeft a b σ p)
      (leftInverseAt (σ ≫ a) (σ ≫ b) (reindexPath p σ))) := by
  rw [leftAt_eq]
  let x := Term.map (pathToEquiv (σ ≫ a) (σ ≫ b)) (roundtrip (σ ≫ a) (σ ≫ b) (reindexPath p σ))
  let y := Term.map (pathToEquiv (σ ≫ a) (σ ≫ b)) (reindexPath p σ)
  let PF := pathFilling ((equivalencesFilling (σ ≫ a) (σ ≫ b)).reindex (projection (interval Δ)))
    ((equivalencesFilling_lawful (σ ≫ a) (σ ≫ b)).reindex _) x y
  let hPF := pathFilling_lawful ((equivalencesFilling (σ ≫ a) (σ ≫ b)).reindex (projection (interval Δ)))
    ((equivalencesFilling_lawful (σ ≫ a) (σ ≫ b)).reindex _) x y
  exact RecoveryChosenTriangle.comparison (univalence (σ ≫ a) (σ ≫ b))
    (pathsFilling (σ ≫ a) (σ ≫ b)) (pathsFilling_lawful (σ ≫ a) (σ ≫ b))
    (equivalencesFilling (σ ≫ a) (σ ≫ b)) (equivalencesFilling_lawful (σ ≫ a) (σ ≫ b))
    (equivToPath (σ ≫ a) (σ ≫ b)) (rightInverseHomotopy (σ ≫ a) (σ ≫ b))
    (reindexPath p σ) (alignedLeft a b σ p)
    (homogeneousConcat (A := homogeneousPath (equivalences (σ ≫ a) (σ ≫ b)) x y) PF hPF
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
end SquareKit.Cubical.Cartesian.RecoverySuffixConditional
end
