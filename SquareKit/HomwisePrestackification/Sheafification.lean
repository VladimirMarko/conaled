import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory

/-!
# Sheafification calculus for homwise prestackification

The change-of-site comparison uses local bijectivity, so its section universe
is independent of the site universes whenever the indicated instances exist.
The extensionality lemmas compare maps of presheaves into a sheaf. They do not
assert that the unit is surjective on global sections.
-/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SquareKit.HomwisePrestackification

open CategoryTheory Opposite MonoidalCategory

universe u v u' v' r

namespace Internal

section LocalExt

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable {P Q R : Cᵒᵖ ⥤ Type r}

/-- Local representatives determine a map into a separated presheaf. -/
theorem local_hom_ext (η : P ⟶ Q) [Presheaf.IsLocallySurjective J η]
    (hR : Presheaf.IsSheaf J R) {f g : Q ⟶ R} (h : η ≫ f = η ≫ g) : f = g := by
  ext X x
  apply (((isSheaf_iff_isSheaf_of_type J R).1 hR).isSeparated _
    (Presheaf.imageSieve_mem J η x)).ext
  rintro Y a ⟨s, hs⟩
  have hf := congr($(f.naturality a.op) x)
  have hg := congr($(g.naturality a.op) x)
  dsimp at hf hg ⊢
  rw [← hf, ← hg, ← hs]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op Y)) s

instance tensor_locallySurjective {P₁ P₂ Q₁ Q₂ : Cᵒᵖ ⥤ Type r}
    (η₁ : P₁ ⟶ Q₁) (η₂ : P₂ ⟶ Q₂)
    [Presheaf.IsLocallySurjective J η₁] [Presheaf.IsLocallySurjective J η₂] :
    Presheaf.IsLocallySurjective J (η₁ ⊗ₘ η₂) where
  imageSieve_mem {U} s := by
    apply J.superset_covering (S := Presheaf.imageSieve η₁ s.1 ⊓
      Presheaf.imageSieve η₂ s.2)
    · rintro V a ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
      exact ⟨(x, y), Prod.ext hx hy⟩
    · exact J.intersection_covering (Presheaf.imageSieve_mem J η₁ s.1)
        (Presheaf.imageSieve_mem J η₂ s.2)

end LocalExt

section Comparison

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
variable (J : GrothendieckTopology C) (K : GrothendieckTopology D) (G : C ⥤ D)
variable [G.IsContinuous J K]
variable [HasWeakSheafify J (Type r)] [HasWeakSheafify K (Type r)]
variable (P : Dᵒᵖ ⥤ Type r)

def comparisonMap : sheafify J (G.op ⋙ P) ⟶ G.op ⋙ sheafify K P :=
  sheafifyLift J (Functor.whiskerLeft G.op (toSheafify K P))
    (G.op_comp_isSheaf J K ((presheafToSheaf K (Type r)).obj P))

@[reassoc]
theorem comparisonMap_unit :
    toSheafify J (G.op ⋙ P) ≫ comparisonMap J K G P =
      Functor.whiskerLeft G.op (toSheafify K P) :=
  toSheafify_sheafifyLift J _ _

variable [G.IsCocontinuous J K]
variable [J.WEqualsLocallyBijective (Type r)] [K.WEqualsLocallyBijective (Type r)]

instance comparisonMap_isIso : IsIso (comparisonMap J K G P) := by
  let : Presheaf.IsLocallyInjective J (Functor.whiskerLeft G.op (toSheafify K P)) :=
    Presheaf.isLocallyInjective_whisker J K G (toSheafify K P)
  let : Presheaf.IsLocallySurjective J (Functor.whiskerLeft G.op (toSheafify K P)) :=
    Presheaf.isLocallySurjective_whisker J K G (toSheafify K P)
  have hi : Presheaf.IsLocallyInjective J (comparisonMap J K G P) :=
    Presheaf.isLocallyInjective_of_isLocallyInjective_of_isLocallySurjective_fac J _
      (comparisonMap_unit J K G P)
  have hs : Presheaf.IsLocallySurjective J (comparisonMap J K G P) :=
    Presheaf.isLocallySurjective_of_isLocallySurjective_fac J (comparisonMap_unit J K G P)
  let φ : (presheafToSheaf J (Type r)).obj (G.op ⋙ P) ⟶
      (G.sheafPushforwardContinuous (Type r) J K).obj
        ((presheafToSheaf K (Type r)).obj P) :=
    ⟨comparisonMap J K G P⟩
  have : IsIso φ := (Sheaf.isLocallyBijective_iff_isIso φ).mp ⟨hi, hs⟩
  exact (sheafToPresheaf J (Type r)).map_isIso φ

def comparisonIso : sheafify J (G.op ⋙ P) ≅ G.op ⋙ sheafify K P :=
  asIso (comparisonMap J K G P)

@[reassoc]
theorem comparisonIso_unit :
    toSheafify J (G.op ⋙ P) ≫ (comparisonIso J K G P).hom =
      Functor.whiskerLeft G.op (toSheafify K P) :=
  comparisonMap_unit J K G P

@[reassoc]
theorem comparisonIso_inv_unit :
    Functor.whiskerLeft G.op (toSheafify K P) ≫ (comparisonIso J K G P).inv =
      toSheafify J (G.op ⋙ P) := by
  rw [← comparisonIso_unit J K G P, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end Comparison

section Products

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable [HasSheafify J (Type r)]

/-- The finite-product structure used throughout the construction. -/
@[instance_reducible]
def sheafificationMonoidal : (sheafification J (Type r)).Monoidal :=
  Functor.Monoidal.ofChosenFiniteProducts _

attribute [local instance] sheafificationMonoidal

def sheafificationUnit : 𝟭 (Cᵒᵖ ⥤ Type r) ⟶ sheafification J (Type r) where
  app P := toSheafify J P
  naturality _ _ f := toSheafify_naturality J f

theorem toSheafify_tensor (P Q : Cᵒᵖ ⥤ Type r) :
    toSheafify J (P ⊗ Q) =
      (toSheafify J P ⊗ₘ toSheafify J Q) ≫
        Functor.LaxMonoidal.μ (sheafification J (Type r)) P Q := by
  simpa [sheafificationUnit] using
    NatTrans.IsMonoidal.tensor (τ := sheafificationUnit J) (X := P) (Y := Q)

theorem toSheafify_tensorUnit :
    toSheafify J (𝟙_ (Cᵒᵖ ⥤ Type r)) =
      Functor.LaxMonoidal.ε (sheafification J (Type r)) := by
  simpa [sheafificationUnit] using NatTrans.IsMonoidal.unit (τ := sheafificationUnit J)

end Products

end Internal

end SquareKit.HomwisePrestackification
