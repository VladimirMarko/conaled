import SquareKit.SheafGroupoidBibundleFunctor

/-! Coherence for the chosen completion and functor-bibundle comparisons on all modifications. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SheafGroupoid.Bundle
open CategoryTheory Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (G H : Operations J) [G.Laws] [H.Laws]

/-- Completion acts functorially on every modification. -/
def completeMapFunctor : (G.pseudofunctor ⟶ H.pseudofunctor) ⥤ (pseudofunctor G ⟶ pseudofunctor H) :=
  postcomp G.pseudofunctor (unit H) ⋙ extend G (pseudofunctor H)

@[simp] theorem completeMapFunctor_obj (F : G.pseudofunctor ⟶ H.pseudofunctor) :
    (completeMapFunctor G H).obj F = completeMap F := rfl

/-- The chosen recovery comparison is natural in all input modifications. -/
def completeMapUnitNatIso :
    completeMapFunctor G H ⋙ precomp (pseudofunctor H) (unit G) ≅ postcomp G.pseudofunctor (unit H) :=
  CategoryTheory.Functor.isoWhiskerLeft (postcomp G.pseudofunctor (unit H)) (universalEquivalence G (pseudofunctor H)).counitIso

@[simp] theorem completeMapUnitNatIso_app (F : G.pseudofunctor ⟶ H.pseudofunctor) :
    (completeMapUnitNatIso G H).app F = completeMap_unit F := rfl

variable {G H} {K : Operations J} [K.Laws]

def completeMapCompRestrictedLeft (F' : H.pseudofunctor ⟶ K.pseudofunctor) :
    (completeMapFunctor G H ⋙ postcomp (pseudofunctor G) (completeMap F')) ⋙ precomp (pseudofunctor K) (unit G) ≅
      postcomp G.pseudofunctor F' ⋙ (completeMapFunctor G K ⋙ precomp (pseudofunctor K) (unit G)) :=
  CategoryTheory.Functor.isoWhiskerLeft (completeMapFunctor G H) (associatorNatIsoMiddle (unit G) (completeMap F')).symm ≪≫
  CategoryTheory.Functor.isoWhiskerRight (completeMapUnitNatIso G H) (postcomp G.pseudofunctor (completeMap F')) ≪≫
  associatorNatIsoLeft G.pseudofunctor (unit H) (completeMap F') ≪≫
  (postcomposing G.pseudofunctor H.pseudofunctor (pseudofunctor K)).mapIso (completeMap_unit F') ≪≫
  (associatorNatIsoLeft G.pseudofunctor F' (unit K)).symm ≪≫
  CategoryTheory.Functor.isoWhiskerLeft (postcomp G.pseudofunctor F') (completeMapUnitNatIso G K).symm

/-- Restriction of the actual chosen compositor is its explicit natural comparison. -/
theorem completeMap_comp_restriction (F : G.pseudofunctor ⟶ H.pseudofunctor)
    (F' : H.pseudofunctor ⟶ K.pseudofunctor) :
    (precomp (pseudofunctor K) (unit G)).map (completeMap_comp F F').hom =
      ((completeMapCompRestrictedLeft F').app F).hom :=
  (universalEquivalence G (pseudofunctor K)).fullyFaithfulFunctor.map_preimage _

/-- Naturality in the first actual input transformation. -/
theorem completeMap_comp_left_naturality {F₁ F₂ : G.pseudofunctor ⟶ H.pseudofunctor}
    (Γ : F₁ ⟶ F₂) (F' : H.pseudofunctor ⟶ K.pseudofunctor) :
    whiskerRight ((completeMapFunctor G H).map Γ) (completeMap F') ≫ (completeMap_comp F₂ F').hom =
      (completeMap_comp F₁ F').hom ≫ (completeMapFunctor G K).map (whiskerRight Γ F') := by
  apply (universalEquivalence G (pseudofunctor K)).fullyFaithfulFunctor.map_injective
  simp only [CategoryTheory.Functor.map_comp]
  change (precomp (pseudofunctor K) (unit G)).map _ ≫
      (precomp (pseudofunctor K) (unit G)).map (completeMap_comp F₂ F').hom =
    (precomp (pseudofunctor K) (unit G)).map (completeMap_comp F₁ F').hom ≫
      (precomp (pseudofunctor K) (unit G)).map _
  rw [completeMap_comp_restriction,completeMap_comp_restriction]
  exact (completeMapCompRestrictedLeft F').hom.naturality Γ

def completeMapCompRestrictedRight (F : G.pseudofunctor ⟶ H.pseudofunctor) :
    (completeMapFunctor H K ⋙ precomp (pseudofunctor K) (completeMap F)) ⋙ precomp (pseudofunctor K) (unit G) ≅
      precomp K.pseudofunctor F ⋙ (completeMapFunctor G K ⋙ precomp (pseudofunctor K) (unit G)) :=
  CategoryTheory.Functor.isoWhiskerLeft (completeMapFunctor H K)
    (associatorNatIsoRight (unit G) (completeMap F) (pseudofunctor K)).symm ≪≫
  CategoryTheory.Functor.isoWhiskerLeft (completeMapFunctor H K)
    ((precomposing G.pseudofunctor (pseudofunctor H) (pseudofunctor K)).mapIso (completeMap_unit F)) ≪≫
  CategoryTheory.Functor.isoWhiskerLeft (completeMapFunctor H K)
    (associatorNatIsoRight F (unit H) (pseudofunctor K)) ≪≫
  CategoryTheory.Functor.isoWhiskerRight (completeMapUnitNatIso H K) (precomp (pseudofunctor K) F) ≪≫
  (associatorNatIsoMiddle F (unit K)).symm ≪≫
  CategoryTheory.Functor.isoWhiskerLeft (precomp K.pseudofunctor F) (completeMapUnitNatIso G K).symm

@[simp] theorem completeMapCompRestrictedRight_app (F : G.pseudofunctor ⟶ H.pseudofunctor)
    (F' : H.pseudofunctor ⟶ K.pseudofunctor) :
    (completeMapCompRestrictedRight F).app F' = (completeMapCompRestrictedLeft F').app F := rfl

/-- Naturality in the second actual input transformation. -/
theorem completeMap_comp_right_naturality (F : G.pseudofunctor ⟶ H.pseudofunctor)
    {F₁ F₂ : H.pseudofunctor ⟶ K.pseudofunctor} (Γ : F₁ ⟶ F₂) :
    whiskerLeft (completeMap F) ((completeMapFunctor H K).map Γ) ≫ (completeMap_comp F F₂).hom =
      (completeMap_comp F F₁).hom ≫ (completeMapFunctor G K).map (whiskerLeft F Γ) := by
  apply (universalEquivalence G (pseudofunctor K)).fullyFaithfulFunctor.map_injective
  simp only [CategoryTheory.Functor.map_comp]
  change (precomp (pseudofunctor K) (unit G)).map _ ≫
      (precomp (pseudofunctor K) (unit G)).map (completeMap_comp F F₂).hom =
    (precomp (pseudofunctor K) (unit G)).map (completeMap_comp F F₁).hom ≫
      (precomp (pseudofunctor K) (unit G)).map _
  rw [completeMap_comp_restriction,completeMap_comp_restriction]
  exact (completeMapCompRestrictedRight F).hom.naturality Γ

/-- The chosen compositor is natural in both modifications, with the actual horizontal composite. -/
theorem completeMap_comp_naturality {F₁ F₂ : G.pseudofunctor ⟶ H.pseudofunctor}
    {E₁ E₂ : H.pseudofunctor ⟶ K.pseudofunctor} (Γ : F₁ ⟶ F₂) (Δ : E₁ ⟶ E₂) :
    (whiskerRight ((completeMapFunctor G H).map Γ) (completeMap E₁) ≫
      whiskerLeft (completeMap F₂) ((completeMapFunctor H K).map Δ)) ≫ (completeMap_comp F₂ E₂).hom =
    (completeMap_comp F₁ E₁).hom ≫
      (completeMapFunctor G K).map (whiskerRight Γ E₁ ≫ whiskerLeft F₂ Δ) := by
  rw [Category.assoc,completeMap_comp_right_naturality,← Category.assoc,completeMap_comp_left_naturality]
  rw [CategoryTheory.Functor.map_comp,Category.assoc]

/-- Recovery intertwines every completed modification with its input. -/
theorem completeMap_map_unit {F F' : G.pseudofunctor ⟶ H.pseudofunctor} (Γ : F ⟶ F') :
    whiskerLeft (unit G) ((completeMapFunctor G H).map Γ) ≫ (completeMap_unit F').hom =
      (completeMap_unit F).hom ≫ whiskerRight Γ (unit H) :=
  (completeMapUnitNatIso G H).hom.naturality Γ

/-- The chosen compositor has the required boundary after recovery. -/
theorem completeMap_comp_unit (F : G.pseudofunctor ⟶ H.pseudofunctor)
    (F' : H.pseudofunctor ⟶ K.pseudofunctor) :
    whiskerLeft (unit G) (completeMap_comp F F').hom ≫ (completeMap_unit (F ≫ F')).hom =
      (α_ (unit G) (completeMap F) (completeMap F')).inv ≫
      whiskerRight (completeMap_unit F).hom (completeMap F') ≫
      (α_ F (unit H) (completeMap F')).hom ≫
      whiskerLeft F (completeMap_unit F').hom ≫ (α_ F F' (unit K)).inv := by
  change (precomp (pseudofunctor K) (unit G)).map _ ≫ _ = _
  rw [completeMap_comp_restriction]
  change ((α_ (unit G) (completeMap F) (completeMap F')).inv ≫
      whiskerRight (completeMap_unit F).hom (completeMap F') ≫
      (α_ F (unit H) (completeMap F')).hom ≫
      whiskerLeft F (completeMap_unit F').hom ≫ (α_ F F' (unit K)).inv ≫
      (completeMap_unit (F ≫ F')).inv) ≫ (completeMap_unit (F ≫ F')).hom = _
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The identity comparison retains the chosen recovery isomorphism. -/
theorem completeMap_id_restriction :
    whiskerLeft (unit G) (completeMap_id (G := G)).hom =
      (completeMap_unit (𝟙 G.pseudofunctor)).hom ≫ (λ_ (unit G)).hom ≫ (ρ_ (unit G)).inv :=
  (universalEquivalence G (pseudofunctor G)).fullyFaithfulFunctor.map_preimage _

private theorem recovery_assoc_boundary {B : Type*} [Bicategory B]
    {a b c d a' b' c' d' : B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (f' : a' ⟶ b') (g' : b' ⟶ c') (h' : c' ⟶ d')
    (u : a ⟶ a') (v : b ⟶ b') (w : c ⟶ c') (z : d ⟶ d')
    (η : u ≫ f' ⟶ f ≫ v) (θ : v ≫ g' ⟶ g ≫ w) (ι : w ≫ h' ⟶ h ≫ z) :
    (α_ u (f' ≫ g') h').inv ≫
      ((α_ u f' g').inv ≫ η ▷ g' ≫ (α_ f v g').hom ≫ f ◁ θ ≫ (α_ f g w).inv) ▷ h' ≫
        (α_ (f ≫ g) w h').hom ≫ (f ≫ g) ◁ ι ≫ (α_ (f ≫ g) h z).inv ≫ (α_ f g h).hom ▷ z =
    u ◁ (α_ f' g' h').hom ≫ (α_ u f' (g' ≫ h')).inv ≫ η ▷ (g' ≫ h') ≫
      (α_ f v (g' ≫ h')).hom ≫
        f ◁ ((α_ v g' h').inv ≫ θ ▷ h' ≫ (α_ g w h').hom ≫ g ◁ ι ≫ (α_ g h z).inv) ≫
          (α_ f (g ≫ h) z).inv := by
  bicategory

variable {L : Operations J} [L.Laws]

/-- Completion preserves the actual associator with its chosen compositors. -/
theorem completeMap_assoc (F : G.pseudofunctor ⟶ H.pseudofunctor)
    (E : H.pseudofunctor ⟶ K.pseudofunctor) (D : K.pseudofunctor ⟶ L.pseudofunctor) :
    whiskerRight (completeMap_comp F E).hom (completeMap D) ≫
        (completeMap_comp (F ≫ E) D).hom ≫
        (completeMapFunctor G L).map (α_ F E D).hom =
      (α_ (completeMap F) (completeMap E) (completeMap D)).hom ≫
        whiskerLeft (completeMap F) (completeMap_comp E D).hom ≫
        (completeMap_comp F (E ≫ D)).hom := by
  apply (universalEquivalence G (pseudofunctor L)).fullyFaithfulFunctor.map_injective
  change whiskerLeft (unit G) _ = whiskerLeft (unit G) _
  apply (cancel_mono (completeMap_unit (F ≫ (E ≫ D))).hom).1
  simp only [whiskerLeft_comp, Category.assoc]
  rw [completeMap_map_unit]
  rw [← Category.assoc (whiskerLeft (unit G) (completeMap_comp (F ≫ E) D).hom)]
  rw [completeMap_comp_unit, completeMap_comp_unit]
  simp only [Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    completeMap_comp_unit]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  rw [associator_naturality_right_assoc]
  rw [← whiskerLeft_comp_assoc, completeMap_comp_unit]
  exact recovery_assoc_boundary F E D (completeMap F) (completeMap E) (completeMap D)
    (unit G) (unit H) (unit K) (unit L)
    (completeMap_unit F).hom (completeMap_unit E).hom (completeMap_unit D).hom

private theorem recovery_left_unit_boundary {B : Type*} [Bicategory B]
    {a b a' b' : B} (f : a ⟶ b) (f' : a' ⟶ b') (k : a' ⟶ a')
    (u : a ⟶ a') (v : b ⟶ b') (η : u ≫ k ⟶ 𝟙 a ≫ u) (θ : u ≫ f' ⟶ f ≫ v) :
    ((α_ u k f').inv ≫ η ▷ f' ≫ (α_ (𝟙 a) u f').hom ≫
      𝟙 a ◁ θ ≫ (α_ (𝟙 a) f v).inv) ≫ (λ_ f).hom ▷ v =
    ((α_ u k f').inv ≫ (η ≫ (λ_ u).hom ≫ (ρ_ u).inv) ▷ f' ≫
      (α_ u (𝟙 a') f').hom) ≫ u ◁ (λ_ f').hom ≫ θ := by
  bicategory

private theorem recovery_right_unit_boundary {B : Type*} [Bicategory B]
    {a b a' b' : B} (f : a ⟶ b) (f' : a' ⟶ b') (k : b' ⟶ b')
    (u : a ⟶ a') (v : b ⟶ b') (η : u ≫ f' ⟶ f ≫ v) (ι : k ⟶ 𝟙 b') :
    ((α_ u f' k).inv ≫ η ▷ k ≫ (α_ f v k).hom ≫
      f ◁ (v ◁ ι ≫ (ρ_ v).hom ≫ (λ_ v).inv) ≫ (α_ f (𝟙 b) v).inv) ≫ (ρ_ f).hom ▷ v =
    u ◁ f' ◁ ι ≫ u ◁ (ρ_ f').hom ≫ η := by
  rw [comp_whiskerLeft_symm u f' ι]
  simp only [Category.assoc]
  rw [← rightUnitor_comp_assoc u f' η, ← rightUnitor_naturality η, whisker_exchange_assoc η ι]
  bicategory

/-- The left identity comparison agrees with the chosen compositor and left unitor. -/
theorem completeMap_left_unit (F : G.pseudofunctor ⟶ H.pseudofunctor) :
    (completeMap_comp (𝟙 G.pseudofunctor) F).hom ≫
        (completeMapFunctor G H).map (λ_ F).hom =
      whiskerRight (completeMap_id (G := G)).hom (completeMap F) ≫ (λ_ (completeMap F)).hom := by
  apply (universalEquivalence G (pseudofunctor H)).fullyFaithfulFunctor.map_injective
  change whiskerLeft (unit G) _ = whiskerLeft (unit G) _
  apply (cancel_mono (completeMap_unit F).hom).1
  simp only [whiskerLeft_comp, Category.assoc]
  rw [completeMap_map_unit]
  rw [← Category.assoc (whiskerLeft (unit G) (completeMap_comp (𝟙 G.pseudofunctor) F).hom),
    completeMap_comp_unit]
  rw [whisker_assoc_symm (unit G) (completeMap_id (G := G)).hom,
    completeMap_id_restriction]
  exact recovery_left_unit_boundary F (completeMap F) (completeMap (𝟙 G.pseudofunctor))
    (unit G) (unit H) (completeMap_unit (𝟙 G.pseudofunctor)).hom (completeMap_unit F).hom

/-- The right identity comparison agrees with the chosen compositor and right unitor. -/
theorem completeMap_right_unit (F : G.pseudofunctor ⟶ H.pseudofunctor) :
    (completeMap_comp F (𝟙 H.pseudofunctor)).hom ≫
        (completeMapFunctor G H).map (ρ_ F).hom =
      whiskerLeft (completeMap F) (completeMap_id (G := H)).hom ≫ (ρ_ (completeMap F)).hom := by
  apply (universalEquivalence G (pseudofunctor H)).fullyFaithfulFunctor.map_injective
  change whiskerLeft (unit G) _ = whiskerLeft (unit G) _
  apply (cancel_mono (completeMap_unit F).hom).1
  simp only [whiskerLeft_comp, Category.assoc]
  rw [completeMap_map_unit]
  rw [← Category.assoc (whiskerLeft (unit G) (completeMap_comp F (𝟙 H.pseudofunctor)).hom),
    completeMap_comp_unit]
  have h : (completeMap_unit (𝟙 H.pseudofunctor)).hom =
      whiskerLeft (unit H) (completeMap_id (G := H)).hom ≫
        (ρ_ (unit H)).hom ≫ (λ_ (unit H)).inv := by
    rw [completeMap_id_restriction]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]
  rw [h]
  exact recovery_right_unit_boundary F (completeMap F) (completeMap (𝟙 H.pseudofunctor))
    (unit G) (unit H) (completeMap_unit F).hom (completeMap_id (G := H)).hom

end SquareKit.SheafGroupoid.Bundle

namespace SquareKit.SheafGroupoid.Bibundle
open CategoryTheory Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {G H : Operations J} [G.Laws] [H.Laws]

/-- The concrete tensor interpretation recovers naturally on every bibundle map. -/
def tensorRecoveryNatIso :
    concreteStackAssignment (G := G) (H := H) ⋙
      precomp (Bundle.pseudofunctor H) (Bundle.unit G) ≅ sourceAssignment :=
  CategoryTheory.Functor.isoWhiskerRight concreteStackAssignmentIso
      (precomp (Bundle.pseudofunctor H) (Bundle.unit G)) ≪≫
    CategoryTheory.Functor.isoWhiskerLeft sourceAssignment
      (Bundle.universalEquivalence G (Bundle.pseudofunctor H)).counitIso

@[simp] theorem tensorRecoveryNatIso_app (P : Bibundle G H) :
    (tensorRecoveryNatIso (G := G) (H := H)).app P = tensorRecovery P := by
  apply Iso.ext
  change (precomp (Bundle.pseudofunctor H) (Bundle.unit G)).map
    (tensorExtensionComparison P).hom ≫ (stackTransformation_recovery P).hom = _
  rw [show (precomp (Bundle.pseudofunctor H) (Bundle.unit G)).map
      (tensorExtensionComparison P).hom =
        (tensorRecovery P).hom ≫ (stackTransformation_recovery P).inv from
    (Bundle.universalEquivalence G (Bundle.pseudofunctor H)).fullyFaithfulFunctor.map_preimage _]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The functor-induced bibundle construction acts on all modifications. -/
def functorBibundleFunctor :
    (G.pseudofunctor ⟶ H.pseudofunctor) ⥤ Bibundle G H :=
  postcomp G.pseudofunctor (Bundle.unit H) ⋙ reconstruction

@[simp] theorem functorBibundleFunctor_obj (F : G.pseudofunctor ⟶ H.pseudofunctor) :
    (functorBibundleFunctor (G := G) (H := H)).obj F = functorBibundle F := rfl

/-- Restriction of the stack comparison is natural before cancellation by full faithfulness. -/
def functorStackComparisonRestricted :
    (functorBibundleFunctor (G := G) (H := H) ⋙ concreteStackAssignment) ⋙
      precomp (Bundle.pseudofunctor H) (Bundle.unit G) ≅
    Bundle.completeMapFunctor G H ⋙ precomp (Bundle.pseudofunctor H) (Bundle.unit G) :=
  CategoryTheory.Functor.isoWhiskerLeft functorBibundleFunctor tensorRecoveryNatIso ≪≫
    CategoryTheory.Functor.isoWhiskerLeft (postcomp G.pseudofunctor (Bundle.unit H)) sourceCounitIso ≪≫
      (Bundle.completeMapUnitNatIso G H).symm

theorem functorStackComparison_restriction (F : G.pseudofunctor ⟶ H.pseudofunctor) :
    (precomp (Bundle.pseudofunctor H) (Bundle.unit G)).map (functorStackComparison F).hom =
      ((functorStackComparisonRestricted (G := G) (H := H)).app F).hom := by
  rw [show (precomp (Bundle.pseudofunctor H) (Bundle.unit G)).map (functorStackComparison F).hom =
      (tensorRecovery (functorBibundle F)).hom ≫
        (reconstructionIso (F ≫ Bundle.unit H)).inv ≫ (Bundle.completeMap_unit F).inv from
    (Bundle.universalEquivalence G (Bundle.pseudofunctor H)).fullyFaithfulFunctor.map_preimage _]
  change _ = (tensorRecoveryNatIso.app (functorBibundle F)).hom ≫
    (reconstructionIso (F ≫ Bundle.unit H)).inv ≫ (Bundle.completeMap_unit F).inv
  rw [tensorRecoveryNatIso_app]

/-- Naturality of the actual chosen functor-bibundle stack comparison. -/
theorem functorStackComparison_naturality {F F' : G.pseudofunctor ⟶ H.pseudofunctor}
    (Γ : F ⟶ F') :
    concreteStackAssignment.map (functorBibundleFunctor.map Γ) ≫ (functorStackComparison F').hom =
      (functorStackComparison F).hom ≫ (Bundle.completeMapFunctor G H).map Γ := by
  apply (Bundle.universalEquivalence G (Bundle.pseudofunctor H)).fullyFaithfulFunctor.map_injective
  simp only [CategoryTheory.Functor.map_comp]
  change (precomp (Bundle.pseudofunctor H) (Bundle.unit G)).map _ ≫
      (precomp (Bundle.pseudofunctor H) (Bundle.unit G)).map (functorStackComparison F').hom =
    (precomp (Bundle.pseudofunctor H) (Bundle.unit G)).map (functorStackComparison F).hom ≫
      (precomp (Bundle.pseudofunctor H) (Bundle.unit G)).map _
  rw [functorStackComparison_restriction, functorStackComparison_restriction]
  exact functorStackComparisonRestricted.hom.naturality Γ

private theorem eqToHom_left_toMap (P : Bundle.Principal H G.objects)
    {l l' : Bundle.LeftAction (H := G) P} (h : l = l') :
    (eqToHom (congrArg (fun a => Bibundle.mk P a) h)).toMap = Bundle.Map.ident P := by
  cases h
  rfl

variable {K : Operations J} [K.Laws]

/-- Reconstruction of a tensor composite has identity underlying right-bundle comparison. -/
theorem reconstructedTensorIso_toMap (Q : Bibundle H K)
    (θ : G.pseudofunctor ⟶ Bundle.pseudofunctor H) :
    (reconstructedTensorIso Q θ).hom.toMap =
      Bundle.Map.ident (Bundle.compositionRightBundle (recoveredRight θ) Q.right Q.left) :=
  eqToHom_left_toMap _ (reconstructedTensor_left Q θ)

/-- The actual tensor reconstruction comparison respects every input modification. -/
theorem reconstructedTensorIso_naturality (Q : Bibundle H K)
    {θ ψ : G.pseudofunctor ⟶ Bundle.pseudofunctor H} (Γ : θ ⟶ ψ) :
    recoveredModification (whiskerRight Γ (tensorTransformation Q)) ≫ (reconstructedTensorIso Q ψ).hom =
      (reconstructedTensorIso Q θ).hom ≫ map (recoveredModification Γ) (𝟙 Q) := by
  apply Map.ext
  change Bundle.Map.comp _ (reconstructedTensorIso Q ψ).hom.toMap =
    Bundle.Map.comp (reconstructedTensorIso Q θ).hom.toMap _
  rw [reconstructedTensorIso_toMap, reconstructedTensorIso_toMap]
  change recoveredModificationRight (whiskerRight Γ (tensorTransformation Q)) =
    (map (recoveredModification Γ) (𝟙 Q)).toMap
  apply tensor_bundle_map_ext Q
  intro x m p k q
  change (Bundle.BalancedAction.tensorMap Q.right Q.left (recoveredModificationRight Γ)).hom.app _ _ = _
  exact (Bundle.BalancedAction.tensorMapFamily_tensorPoint Q.right Q.left
    (recoveredModificationRight Γ) x m p k q).trans
      (mapFamily_tensorPoint (recoveredModification Γ) (𝟙 Q) x m p k q).symm

/-- Tensoring on the right retains the actual balanced map on every morphism. -/
def tensorRightFunctor (Q : Bibundle H K) : Bibundle G H ⥤ Bibundle G K where
  obj P := tensor P Q
  map f := map f (𝟙 Q)
  map_id P := map_id P Q
  map_comp f g := by
    have e := map_comp f g (𝟙 Q) (𝟙 Q)
    have hi : Map.comp (𝟙 Q) (𝟙 Q) = 𝟙 Q := Category.id_comp (𝟙 Q)
    rw [hi] at e
    exact e

/-- Tensor reconstruction is natural in the entire source mapping category. -/
def reconstructedTensorNatIso (Q : Bibundle H K) :
    postcomp G.pseudofunctor (tensorTransformation Q) ⋙ reconstruction ≅
      reconstruction ⋙ tensorRightFunctor Q :=
  NatIso.ofComponents (reconstructedTensorIso Q) (fun Γ => reconstructedTensorIso_naturality Q Γ)

/-- The source comparison respects all maps in the first tensor factor. -/
def tensorSourceComparisonNatIso (Q : Bibundle H K) :
    sourceAssignment (G := G) (H := H) ⋙ postcomp G.pseudofunctor (tensorTransformation Q) ≅
      tensorRightFunctor Q ⋙ sourceAssignment :=
  CategoryTheory.Functor.isoWhiskerLeft
      (sourceAssignment ⋙ postcomp G.pseudofunctor (tensorTransformation Q)) sourceCounitIso.symm ≪≫
    CategoryTheory.Functor.isoWhiskerRight
      (CategoryTheory.Functor.isoWhiskerLeft sourceAssignment (reconstructedTensorNatIso Q)) sourceAssignment ≪≫
    CategoryTheory.Functor.isoWhiskerRight
      (CategoryTheory.Functor.isoWhiskerRight sourceUnitIso.symm (tensorRightFunctor Q)) sourceAssignment

@[simp] theorem tensorSourceComparisonNatIso_app (P : Bibundle G H) (Q : Bibundle H K) :
    (tensorSourceComparisonNatIso Q).app P = tensorSourceComparison P Q := by
  apply Iso.ext
  rfl

/-- Restricted tensor composition retains the chosen recovery and source comparisons. -/
def tensorStackCompRestrictedLeft (Q : Bibundle H K) :
    (concreteStackAssignment (G := G) (H := H) ⋙
      postcomp (Bundle.pseudofunctor G) (tensorTransformation Q)) ⋙
        precomp (Bundle.pseudofunctor K) (Bundle.unit G) ≅
    tensorRightFunctor Q ⋙ (concreteStackAssignment ⋙
      precomp (Bundle.pseudofunctor K) (Bundle.unit G)) :=
  CategoryTheory.Functor.isoWhiskerLeft concreteStackAssignment
      (associatorNatIsoMiddle (Bundle.unit G) (tensorTransformation Q)).symm ≪≫
    CategoryTheory.Functor.isoWhiskerRight tensorRecoveryNatIso
      (postcomp G.pseudofunctor (tensorTransformation Q)) ≪≫
    tensorSourceComparisonNatIso Q ≪≫
    CategoryTheory.Functor.isoWhiskerLeft (tensorRightFunctor Q) tensorRecoveryNatIso.symm

theorem tensorStackComp_restriction (P : Bibundle G H) (Q : Bibundle H K) :
    (precomp (Bundle.pseudofunctor K) (Bundle.unit G)).map (tensorStackComp P Q).hom =
      ((tensorStackCompRestrictedLeft Q).app P).hom := by
  rw [show (precomp (Bundle.pseudofunctor K) (Bundle.unit G)).map (tensorStackComp P Q).hom =
      (α_ (Bundle.unit G) (tensorTransformation P) (tensorTransformation Q)).inv ≫
        whiskerRight (tensorRecovery P).hom (tensorTransformation Q) ≫
          (tensorSourceComparison P Q).hom ≫ (tensorRecovery (tensor P Q)).inv from
    (Bundle.universalEquivalence G (Bundle.pseudofunctor K)).fullyFaithfulFunctor.map_preimage _]
  change _ = (α_ (Bundle.unit G) (tensorTransformation P) (tensorTransformation Q)).inv ≫
    whiskerRight (tensorRecoveryNatIso.app P).hom (tensorTransformation Q) ≫
      ((tensorSourceComparisonNatIso Q).app P).hom ≫ (tensorRecoveryNatIso.app (tensor P Q)).inv
  rw [tensorRecoveryNatIso_app, tensorSourceComparisonNatIso_app, tensorRecoveryNatIso_app]

/-- The chosen tensor-stack compositor respects all maps in its first factor. -/
theorem tensorStackComp_left_naturality {P P' : Bibundle G H} (f : P ⟶ P') (Q : Bibundle H K) :
    whiskerRight (concreteStackAssignment.map f) (tensorTransformation Q) ≫ (tensorStackComp P' Q).hom =
      (tensorStackComp P Q).hom ≫ concreteStackAssignment.map (map f (𝟙 Q)) := by
  apply (Bundle.universalEquivalence G (Bundle.pseudofunctor K)).fullyFaithfulFunctor.map_injective
  simp only [CategoryTheory.Functor.map_comp]
  change (precomp (Bundle.pseudofunctor K) (Bundle.unit G)).map _ ≫
      (precomp (Bundle.pseudofunctor K) (Bundle.unit G)).map (tensorStackComp P' Q).hom =
    (precomp (Bundle.pseudofunctor K) (Bundle.unit G)).map (tensorStackComp P Q).hom ≫
      (precomp (Bundle.pseudofunctor K) (Bundle.unit G)).map _
  rw [tensorStackComp_restriction, tensorStackComp_restriction]
  exact (tensorStackCompRestrictedLeft Q).hom.naturality f

end SquareKit.SheafGroupoid.Bibundle
