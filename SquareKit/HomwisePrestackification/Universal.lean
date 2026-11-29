import SquareKit.HomwisePrestackification.Modifications
import SquareKit.EquivalenceSquare

/-! # The full prestack reflection and actual-unit recovery -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SquareKit.HomwisePrestackification

open CategoryTheory Opposite Bicategory
open StackDescentTransformation
open scoped Pseudofunctor.StrongTrans

universe u v r w

variable {C : Type u} [Category.{v} C]

theorem over_bot (X : C) : (⊥ : GrothendieckTopology C).over X = ⊥ := by
  ext A R
  change Sieve.overEquiv A R = ⊤ ↔ R = ⊤
  simp

instance isPrestack_bot (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{r, w}) : F.IsPrestack ⊥ where
  isSheaf {X} M N := by
    rw [over_bot]
    exact Presheaf.isSheaf_bot (F.presheafHom M N)

variable (J : GrothendieckTopology C)
variable [∀ X : C, HasSheafify (J.over X) (Type r)]
variable [∀ X : C, (J.over X).WEqualsLocallyBijective (Type r)]
variable (F T : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{r, w}) [T.IsPrestack J]

instance precomp_essSurj : (Bicategory.precomp T (unit J F)).EssSurj where
  mem_essImage α := ⟨extension J α, ⟨extensionRecovery J α⟩⟩

instance precomp_isEquivalence : (Bicategory.precomp T (unit J F)).IsEquivalence where

/-- Precomposition with the actual unit identifies the full categories of
strong transformations and all modifications into every prestack. -/
def universalEquivalence : (prestackify J F ⟶ T) ≌ (F ⟶ T) :=
  (Bicategory.precomp T (unit J F)).asEquivalence

@[simp]
theorem universalEquivalence_functor :
    (universalEquivalence J F T).functor = Bicategory.precomp T (unit J F) := rfl

variable {T} {T' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{r, w}} [T'.IsPrestack J]

/-- Target naturality is the native bicategorical associator, on transformations
and every modification. -/
def postcompositionSquare (k : T ⟶ T') :
    (universalEquivalence J F T).functor ⋙ Bicategory.postcomp F k ≅
      Bicategory.postcomp (prestackify J F) k ⋙ (universalEquivalence J F T').functor :=
  Bicategory.associatorNatIsoMiddle (unit J F) k

/-- The inverse reflection is natural under target postcomposition as well. -/
def extensionSquare (k : T ⟶ T') :
    Bicategory.postcomp F k ⋙ (universalEquivalence J F T').inverse ≅
      (universalEquivalence J F T).inverse ⋙ Bicategory.postcomp (prestackify J F) k :=
  inverseSquareAcross (universalEquivalence J F T) (universalEquivalence J F T')
    (Bicategory.postcomp F k) (Bicategory.postcomp (prestackify J F) k)
    (postcompositionSquare J F k)

/-- The naturality square respects the actual equivalence counits. -/
@[reassoc]
theorem extensionSquare_spec (k : T ⟶ T') (α : F ⟶ T) :
    (universalEquivalence J F T').counitIso.inv.app (α ≫ k) ≫
        (Bicategory.precomp T' (unit J F)).map ((extensionSquare J F k).hom.app α) =
      (Bicategory.postcomp F k).map ((universalEquivalence J F T).counitIso.inv.app α) ≫
        (postcompositionSquare J F k).hom.app ((universalEquivalence J F T).inverse.obj α) :=
  inverseSquareAcross_spec (universalEquivalence J F T) (universalEquivalence J F T')
    (Bicategory.postcomp F k) (Bicategory.postcomp (prestackify J F) k)
    (postcompositionSquare J F k) α

section Recovery

variable [F.IsPrestack J]

instance unitFunctor_full (X : C) : (unitFunctor J F X).Full where
  map_surjective {M N} := (recoveredHomEquiv J F M N).surjective

instance unitFunctor_faithful (X : C) : (unitFunctor J F X).Faithful where
  map_injective {M N} := (recoveredHomEquiv J F M N).injective

instance unitFunctor_essSurj (X : C) : (unitFunctor J F X).EssSurj where
  mem_essImage M := ⟨M.obj, ⟨Iso.refl _⟩⟩

instance unitFunctor_isEquivalence (X : C) : (unitFunctor J F X).IsEquivalence where

/-- The fiberwise recovery equivalence has the actual unit as forward functor. -/
def alreadyPrestackEquivalence (X : C) : F.obj (.mk (op X)) ≌ Fiber J F X :=
  (unitFunctor J F X).asEquivalence

omit [∀ X : C, (J.over X).WEqualsLocallyBijective (Type r)] in
@[simp]
theorem alreadyPrestackEquivalence_functor (X : C) :
    (alreadyPrestackEquivalence J F X).functor = unitFunctor J F X := rfl

/-- Recovery is a native strong transformation, including restriction coherence. -/
def recovery : prestackify J F ⟶ F := extension J (𝟙 F)

def recoveryUnit : unit J F ≫ recovery J F ≅ 𝟙 F :=
  extensionRecovery J (𝟙 F)

/-- The other composite is recovered as a full native modification isomorphism. -/
def recoveryCounit : recovery J F ≫ unit J F ≅ 𝟙 (prestackify J F) :=
  (Bicategory.precomp (prestackify J F) (unit J F)).preimageIso
    ((α_ (unit J F) (recovery J F) (unit J F)).symm ≪≫
      whiskerRightIso (recoveryUnit J F) (unit J F) ≪≫
      (λ_ (unit J F)) ≪≫ (ρ_ (unit J F)).symm)

end Recovery

end SquareKit.HomwisePrestackification
