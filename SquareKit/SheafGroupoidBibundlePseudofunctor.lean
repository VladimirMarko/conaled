import Mathlib.CategoryTheory.Bicategory.InducedBicategory
import SquareKit.SheafGroupoidBibundleStackTensorCoherence

/-! The actual balanced tensor interpretation, with its chosen coherent comparisons. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SheafGroupoid
open CategoryTheory Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans
universe u v
variable {C : Type u} [Category.{v} C]

/-- Lawful represented groupoids with all strong transformations between their represented pseudofunctors. -/
abbrev TransformationBicategory (J : GrothendieckTopology C) :=
  InducedBicategory (Pseudofunctor (LocallyDiscrete (Sheaf J (Type (max u v)))ᵒᵖ)
    Cat.{max u v, max (u + 1) (v + 1)})
    (fun G : SheafGroupoid J => G.toOperations.pseudofunctor)

end SquareKit.SheafGroupoid

namespace SquareKit.SheafGroupoid.Bibundle
open CategoryTheory Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- Principal bibundles act on all principal-bundle stacks by the actual balanced tensor. -/
def tensorPseudofunctor : SheafGroupoid J ⥤ᵖ
    Pseudofunctor (LocallyDiscrete (Sheaf J (Type (max u v)))ᵒᵖ)
      Cat.{max u v, max (u + 1) (v + 1)} where
  obj G := Bundle.pseudofunctor G.toOperations
  map P := tensorTransformation P
  map₂ f := concreteStackAssignment.map f
  map₂_id P := concreteStackAssignment.map_id P
  map₂_comp f g := concreteStackAssignment.map_comp f g
  mapId G := tensorStackUnit (G := G.toOperations)
  mapComp P Q := (tensorStackComp P Q).symm
  map₂_whisker_left := by
    intro G H K P Q Q' f
    apply (Iso.eq_inv_comp (tensorStackComp P Q)).2
    exact (TensorMaps.tensorStackComp_right_naturality f P).symm
  map₂_whisker_right := by
    intro G H K P P' f Q
    apply (Iso.eq_inv_comp (tensorStackComp P Q)).2
    exact (tensorStackComp_left_naturality f Q).symm
  map₂_associator := by
    intro G H K L P Q R
    apply (Iso.eq_inv_comp (tensorStackComp (tensor P Q) R)).2
    apply (Iso.eq_inv_comp (whiskerRightIso (tensorStackComp P Q) (tensorTransformation R))).2
    exact TensorCoherence.tensorStackComp_assoc P Q R
  map₂_left_unitor := by
    intro G H P
    apply (Iso.eq_inv_comp (tensorStackComp (Bibundle.identity G.toOperations) P)).2
    exact TensorCoherence.tensorStackComp_left_unit P
  map₂_right_unitor := by
    intro G H P
    apply (Iso.eq_inv_comp (tensorStackComp P (Bibundle.identity H.toOperations))).2
    exact TensorCoherence.tensorStackComp_right_unit P

/-- The pseudofunctor retains the established equivalence on every mapping category. -/
def tensorHomEquivalence (G H : SheafGroupoid J) :
    (G ⟶ H) ≌ (tensorPseudofunctor.obj G ⟶ tensorPseudofunctor.obj H) :=
  concreteStackEquivalence

/-- Its action on maps is the actual chosen tensor action, not a replacement equivalence. -/
theorem tensorHomEquivalence_functor (G H : SheafGroupoid J) :
    (tensorHomEquivalence G H).functor = tensorPseudofunctor.mapFunctor G H := rfl

variable {G H K : Operations J} [G.Laws] [H.Laws] [K.Laws]

/-- The actual functor-bibundle comparison is natural on the whole mapping category. -/
def functorStackComparisonNatIso :
    functorBibundleFunctor (G := G) (H := H) ⋙ concreteStackAssignment ≅
      Bundle.completeMapFunctor G H :=
  NatIso.ofComponents functorStackComparison (fun Γ => functorStackComparison_naturality Γ)

/-- Chosen tensor composition as a natural isomorphism in its first factor. -/
def tensorStackCompNatIsoLeft (Q : Bibundle H K) :
    concreteStackAssignment (G := G) (H := H) ⋙ postcomp (Bundle.pseudofunctor G) (tensorTransformation Q) ≅
      tensorRightFunctor Q ⋙ concreteStackAssignment :=
  NatIso.ofComponents (fun P => tensorStackComp P Q) (fun f => tensorStackComp_left_naturality f Q)

/-- Chosen completion composition as a natural isomorphism in its first factor. -/
def completeMapCompNatIsoLeft (E : H.pseudofunctor ⟶ K.pseudofunctor) :
    Bundle.completeMapFunctor G H ⋙ postcomp (Bundle.pseudofunctor G) (Bundle.completeMap E) ≅
      postcomp G.pseudofunctor E ⋙ Bundle.completeMapFunctor G K :=
  NatIso.ofComponents (fun F => Bundle.completeMap_comp F E)
    (fun Γ => Bundle.completeMap_comp_left_naturality Γ E)

/-- The image of the chosen functor-bibundle compositor is natural before full-faithful recovery. -/
def functorBibundleCompImageNatIsoLeft (E : H.pseudofunctor ⟶ K.pseudofunctor) :
    (functorBibundleFunctor (G := G) (H := H) ⋙ tensorRightFunctor (functorBibundle E)) ⋙
      concreteStackAssignment ≅
    (postcomp G.pseudofunctor E ⋙ functorBibundleFunctor) ⋙ concreteStackAssignment :=
  CategoryTheory.Functor.isoWhiskerLeft functorBibundleFunctor
    (tensorStackCompNatIsoLeft (functorBibundle E)).symm ≪≫
  CategoryTheory.Functor.isoWhiskerRight functorStackComparisonNatIso
    (postcomp (Bundle.pseudofunctor G) (tensorTransformation (functorBibundle E))) ≪≫
  CategoryTheory.Functor.isoWhiskerLeft (Bundle.completeMapFunctor G H)
    ((postcomposing (Bundle.pseudofunctor G) (Bundle.pseudofunctor H) (Bundle.pseudofunctor K)).mapIso
      (functorStackComparison E)) ≪≫
  completeMapCompNatIsoLeft E ≪≫
  CategoryTheory.Functor.isoWhiskerLeft (postcomp G.pseudofunctor E) functorStackComparisonNatIso.symm

private theorem functorBibundleComp_image_left (F : G.pseudofunctor ⟶ H.pseudofunctor)
    (E : H.pseudofunctor ⟶ K.pseudofunctor) :
    concreteStackAssignment.map (functorBibundleComp F E).hom =
      ((functorBibundleCompImageNatIsoLeft E).app F).hom :=
  concreteStackEquivalence.fullyFaithfulFunctor.map_preimage _

/-- The chosen functor-bibundle compositor respects every modification in its first factor. -/
@[reassoc] theorem functorBibundleComp_left_naturality {F F' : G.pseudofunctor ⟶ H.pseudofunctor}
    (Γ : F ⟶ F') (E : H.pseudofunctor ⟶ K.pseudofunctor) :
    Bibundle.map (functorBibundleFunctor.map Γ) (𝟙 (functorBibundle E)) ≫
      (functorBibundleComp F' E).hom =
    (functorBibundleComp F E).hom ≫ functorBibundleFunctor.map (whiskerRight Γ E) := by
  apply concreteStackEquivalence.fullyFaithfulFunctor.map_injective
  simp only [CategoryTheory.Functor.map_comp]
  exact (congrArg (fun z =>
    concreteStackAssignment.map (Bibundle.map (functorBibundleFunctor.map Γ) (𝟙 (functorBibundle E))) ≫ z)
      (functorBibundleComp_image_left F' E)).trans
    (((functorBibundleCompImageNatIsoLeft E).hom.naturality Γ).trans
      (congrArg (fun z => z ≫ concreteStackAssignment.map (functorBibundleFunctor.map (whiskerRight Γ E)))
        (functorBibundleComp_image_left F E).symm))

/-- Chosen tensor composition as a natural isomorphism in its second factor. -/
def tensorStackCompNatIsoRight (P : Bibundle G H) :
    concreteStackAssignment (G := H) (H := K) ⋙ precomp (Bundle.pseudofunctor K) (tensorTransformation P) ≅
      TensorMaps.tensorLeftFunctor P ⋙ concreteStackAssignment :=
  NatIso.ofComponents (fun Q => tensorStackComp P Q)
    (fun f => TensorMaps.tensorStackComp_right_naturality f P)

/-- Chosen completion composition as a natural isomorphism in its second factor. -/
def completeMapCompNatIsoRight (F : G.pseudofunctor ⟶ H.pseudofunctor) :
    Bundle.completeMapFunctor H K ⋙ precomp (Bundle.pseudofunctor K) (Bundle.completeMap F) ≅
      precomp K.pseudofunctor F ⋙ Bundle.completeMapFunctor G K :=
  NatIso.ofComponents (fun E => Bundle.completeMap_comp F E)
    (fun Γ => Bundle.completeMap_comp_right_naturality F Γ)

/-- The image of the chosen functor-bibundle compositor is natural in the second input. -/
def functorBibundleCompImageNatIsoRight (F : G.pseudofunctor ⟶ H.pseudofunctor) :
    (functorBibundleFunctor (G := H) (H := K) ⋙ TensorMaps.tensorLeftFunctor (functorBibundle F)) ⋙
      concreteStackAssignment ≅
    (precomp K.pseudofunctor F ⋙ functorBibundleFunctor) ⋙ concreteStackAssignment :=
  CategoryTheory.Functor.isoWhiskerLeft functorBibundleFunctor
    (tensorStackCompNatIsoRight (functorBibundle F)).symm ≪≫
  CategoryTheory.Functor.isoWhiskerLeft (functorBibundleFunctor ⋙ concreteStackAssignment)
    ((precomposing (Bundle.pseudofunctor G) (Bundle.pseudofunctor H) (Bundle.pseudofunctor K)).mapIso
      (functorStackComparison F)) ≪≫
  CategoryTheory.Functor.isoWhiskerRight functorStackComparisonNatIso
    (precomp (Bundle.pseudofunctor K) (Bundle.completeMap F)) ≪≫
  completeMapCompNatIsoRight F ≪≫
  CategoryTheory.Functor.isoWhiskerLeft (precomp K.pseudofunctor F) functorStackComparisonNatIso.symm

private theorem functorBibundleComp_image_right (F : G.pseudofunctor ⟶ H.pseudofunctor)
    (E : H.pseudofunctor ⟶ K.pseudofunctor) :
    concreteStackAssignment.map (functorBibundleComp F E).hom =
      ((functorBibundleCompImageNatIsoRight F).app E).hom :=
  concreteStackEquivalence.fullyFaithfulFunctor.map_preimage _

/-- The chosen functor-bibundle compositor respects every modification in its second factor. -/
@[reassoc] theorem functorBibundleComp_right_naturality (F : G.pseudofunctor ⟶ H.pseudofunctor)
    {E E' : H.pseudofunctor ⟶ K.pseudofunctor} (Γ : E ⟶ E') :
    Bibundle.map (𝟙 (functorBibundle F)) (functorBibundleFunctor.map Γ) ≫
      (functorBibundleComp F E').hom =
    (functorBibundleComp F E).hom ≫ functorBibundleFunctor.map (whiskerLeft F Γ) := by
  apply concreteStackEquivalence.fullyFaithfulFunctor.map_injective
  simp only [CategoryTheory.Functor.map_comp]
  exact (congrArg (fun z =>
    concreteStackAssignment.map (Bibundle.map (𝟙 (functorBibundle F)) (functorBibundleFunctor.map Γ)) ≫ z)
      (functorBibundleComp_image_right F E')).trans
    (((functorBibundleCompImageNatIsoRight F).hom.naturality Γ).trans
      (congrArg (fun z => z ≫ concreteStackAssignment.map (functorBibundleFunctor.map (whiskerLeft F Γ)))
        (functorBibundleComp_image_right F E).symm))

/-- Full-faithful recovery preserves the exact chosen unit image. -/
theorem functorBibundleUnit_image :
    concreteStackAssignment.map (functorBibundleUnit (G := G)).hom =
    (functorStackComparison (𝟙 G.pseudofunctor)).hom ≫
      (Bundle.completeMap_id (G := G)).hom ≫ (tensorStackUnit (G := G)).inv :=
  concreteStackEquivalence.fullyFaithfulFunctor.map_preimage _

/-- Full-faithful recovery preserves the exact chosen compositor image. -/
theorem functorBibundleComp_image (F : G.pseudofunctor ⟶ H.pseudofunctor)
    (E : H.pseudofunctor ⟶ K.pseudofunctor) :
    concreteStackAssignment.map (functorBibundleComp F E).hom =
    (tensorStackComp (functorBibundle F) (functorBibundle E)).inv ≫
      whiskerRight (functorStackComparison F).hom (tensorTransformation (functorBibundle E)) ≫
      whiskerLeft (Bundle.completeMap F) (functorStackComparison E).hom ≫
      (Bundle.completeMap_comp F E).hom ≫ (functorStackComparison (F ≫ E)).inv :=
  concreteStackEquivalence.fullyFaithfulFunctor.map_preimage _

/-- The image of every functor-bibundle map is conjugation by the chosen comparison. -/
theorem functorBibundleMap_image {F F' : G.pseudofunctor ⟶ H.pseudofunctor}
    (Γ : F ⟶ F') :
    concreteStackAssignment.map (functorBibundleFunctor.map Γ) =
    (functorStackComparison F).hom ≫ (Bundle.completeMapFunctor G H).map Γ ≫
      (functorStackComparison F').inv := by
  simpa only [Category.assoc] using
    (Iso.eq_comp_inv (functorStackComparison F')).2 (functorStackComparison_naturality Γ)

private theorem tensor_first_map_image {P P' : Bibundle G H} (f : P ⟶ P') (Q : Bibundle H K) :
    concreteStackAssignment.map (Bibundle.map f (𝟙 Q)) =
    (tensorStackComp P Q).inv ≫ whiskerRight (concreteStackAssignment.map f) (tensorTransformation Q) ≫
      (tensorStackComp P' Q).hom :=
  (Iso.eq_inv_comp (tensorStackComp P Q)).2 (tensorStackComp_left_naturality f Q).symm

private theorem tensor_left_unitor_image (P : Bibundle G H) :
    concreteStackAssignment.map (Bibundle.leftUnitor P).hom =
    (tensorStackComp (Bibundle.identity G) P).inv ≫
      whiskerRight (tensorStackUnit (G := G)).hom (tensorTransformation P) ≫
        (Bicategory.leftUnitor (tensorTransformation P)).hom :=
  (Iso.eq_inv_comp (tensorStackComp (Bibundle.identity G) P)).2
    (TensorCoherence.tensorStackComp_left_unit P)

private theorem left_unit_comparison {B : Type*} [Bicategory B] {a b : B}
    {i : a ⟶ a} {f' f : a ⟶ b} (u : i ≅ 𝟙 a) (j : f' ≅ f) :
    u.hom ▷ f' ≫ (λ_ f').hom =
      i ◁ j.hom ≫ u.hom ▷ f ≫ (λ_ f).hom ≫ j.inv := by
  rw [whisker_exchange_assoc u.hom j.hom, leftUnitor_naturality_assoc j.hom]
  simp only [Iso.hom_inv_id, Category.comp_id]

/-- The chosen functor-bibundle unit and compositor respect the actual left unitor. -/
theorem functorBibundle_left_unit (F : G.pseudofunctor ⟶ H.pseudofunctor) :
    Bibundle.map (functorBibundleUnit (G := G)).hom (𝟙 (functorBibundle F)) ≫
      (Bibundle.leftUnitor (functorBibundle F)).hom =
    (functorBibundleComp (𝟙 G.pseudofunctor) F).hom ≫
      functorBibundleFunctor.map (Bicategory.leftUnitor F).hom := by
  apply concreteStackEquivalence.fullyFaithfulFunctor.map_injective
  simp only [CategoryTheory.Functor.map_comp]
  change concreteStackAssignment.map
      (Bibundle.map (functorBibundleUnit (G := G)).hom (𝟙 (functorBibundle F))) ≫
      concreteStackAssignment.map (Bibundle.leftUnitor (functorBibundle F)).hom =
    concreteStackAssignment.map (functorBibundleComp (𝟙 G.pseudofunctor) F).hom ≫
      concreteStackAssignment.map (functorBibundleFunctor.map (Bicategory.leftUnitor F).hom)
  rw [tensor_first_map_image, tensor_left_unitor_image, functorBibundleUnit_image,
    functorBibundleComp_image, functorBibundleMap_image]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, comp_whiskerRight]
  rw [← Category.assoc (Bundle.completeMap_comp (𝟙 G.pseudofunctor) F).hom,
    Bundle.completeMap_left_unit]
  simp only [Category.assoc]
  simp only [inv_hom_whiskerRight_assoc]
  have h := left_unit_comparison (Bundle.completeMap_id (G := G)) (functorStackComparison F)
  simpa only [Category.assoc] using
    congrArg (fun z => (tensorStackComp (functorBibundle (𝟙 G.pseudofunctor))
      (functorBibundle F)).inv ≫
        whiskerRight (functorStackComparison (𝟙 G.pseudofunctor)).hom
          (tensorTransformation (functorBibundle F)) ≫ z) h

private theorem tensor_second_map_image (P : Bibundle G H) {Q Q' : Bibundle H K} (f : Q ⟶ Q') :
    concreteStackAssignment.map (Bibundle.map (𝟙 P) f) =
    (tensorStackComp P Q).inv ≫ whiskerLeft (tensorTransformation P) (concreteStackAssignment.map f) ≫
      (tensorStackComp P Q').hom :=
  (Iso.eq_inv_comp (tensorStackComp P Q)).2 (TensorMaps.tensorStackComp_right_naturality f P).symm

private theorem tensor_right_unitor_image (P : Bibundle G H) :
    concreteStackAssignment.map (Bibundle.rightUnitor P).hom =
    (tensorStackComp P (Bibundle.identity H)).inv ≫
      whiskerLeft (tensorTransformation P) (tensorStackUnit (G := H)).hom ≫
        (Bicategory.rightUnitor (tensorTransformation P)).hom :=
  (Iso.eq_inv_comp (tensorStackComp P (Bibundle.identity H))).2
    (TensorCoherence.tensorStackComp_right_unit P)

private theorem right_unit_comparison {B : Type*} [Bicategory B] {a b : B}
    {i : b ⟶ b} {f' f : a ⟶ b} (u : i ≅ 𝟙 b) (j : f' ≅ f) :
    f' ◁ u.hom ≫ (ρ_ f').hom =
      j.hom ▷ i ≫ f ◁ u.hom ≫ (ρ_ f).hom ≫ j.inv := by
  rw [← whisker_exchange_assoc j.hom u.hom, rightUnitor_naturality_assoc j.hom]
  simp only [Iso.hom_inv_id, Category.comp_id]

/-- The chosen functor-bibundle unit and compositor respect the actual right unitor. -/
theorem functorBibundle_right_unit (F : G.pseudofunctor ⟶ H.pseudofunctor) :
    Bibundle.map (𝟙 (functorBibundle F)) (functorBibundleUnit (G := H)).hom ≫
      (Bibundle.rightUnitor (functorBibundle F)).hom =
    (functorBibundleComp F (𝟙 H.pseudofunctor)).hom ≫
      functorBibundleFunctor.map (Bicategory.rightUnitor F).hom := by
  apply concreteStackEquivalence.fullyFaithfulFunctor.map_injective
  simp only [CategoryTheory.Functor.map_comp]
  change concreteStackAssignment.map
      (Bibundle.map (𝟙 (functorBibundle F)) (functorBibundleUnit (G := H)).hom) ≫
      concreteStackAssignment.map (Bibundle.rightUnitor (functorBibundle F)).hom =
    concreteStackAssignment.map (functorBibundleComp F (𝟙 H.pseudofunctor)).hom ≫
      concreteStackAssignment.map (functorBibundleFunctor.map (Bicategory.rightUnitor F).hom)
  rw [tensor_second_map_image, tensor_right_unitor_image, functorBibundleUnit_image,
    functorBibundleComp_image, functorBibundleMap_image]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, whiskerLeft_comp]
  rw [← Category.assoc (Bundle.completeMap_comp F (𝟙 H.pseudofunctor)).hom,
    Bundle.completeMap_right_unit]
  simp only [Category.assoc, whiskerLeft_inv_hom_assoc]
  rw [← whisker_exchange_assoc (functorStackComparison F).hom
    (functorStackComparison (𝟙 H.pseudofunctor)).hom]
  have h := right_unit_comparison (Bundle.completeMap_id (G := H)) (functorStackComparison F)
  simpa only [Category.assoc] using
    congrArg (fun z => (tensorStackComp (functorBibundle F)
      (functorBibundle (𝟙 H.pseudofunctor))).inv ≫
        whiskerLeft (tensorTransformation (functorBibundle F))
          (functorStackComparison (𝟙 H.pseudofunctor)).hom ≫ z) h

private theorem associativity_comparison {B : Type*} [Bicategory B] {a b c d : B}
    {f' f : a ⟶ b} {g' g : b ⟶ c} {h' h : c ⟶ d}
    {t : a ⟶ c} {s : b ⟶ d} {z : a ⟶ d}
    (i : f' ≅ f) (j : g' ≅ g) (k : h' ≅ h)
    (m : f ≫ g ≅ t) (n : g ≫ h ≅ s) (r : t ≫ h ⟶ z) (v : f ≫ s ⟶ z)
    (hc : m.hom ▷ h ≫ r = (α_ f g h).hom ≫ f ◁ n.hom ≫ v) :
    i.hom ▷ g' ▷ h' ≫ (f ◁ j.hom) ▷ h' ≫ m.hom ▷ h' ≫ t ◁ k.hom ≫ r =
      (α_ f' g' h').hom ≫ f' ◁ j.hom ▷ h' ≫ f' ◁ g ◁ k.hom ≫
        f' ◁ n.hom ≫ i.hom ▷ s ≫ v := by
  rw [← whisker_exchange_assoc m.hom k.hom, hc]
  rw [associator_naturality_right_assoc, associator_naturality_middle_assoc,
    associator_naturality_left_assoc]
  rw [← whisker_exchange_assoc i.hom (j.hom ▷ h'),
    ← whisker_exchange_assoc i.hom (g ◁ k.hom), ← whisker_exchange_assoc i.hom n.hom]

variable {L : Operations J} [L.Laws]

private theorem tensor_associator_image (P : Bibundle G H) (Q : Bibundle H K) (R : Bibundle K L) :
    concreteStackAssignment.map (Bibundle.associator P Q R).hom =
    (tensorStackComp (tensor P Q) R).inv ≫
      whiskerRight (tensorStackComp P Q).inv (tensorTransformation R) ≫
      (Bicategory.associator (tensorTransformation P) (tensorTransformation Q) (tensorTransformation R)).hom ≫
      whiskerLeft (tensorTransformation P) (tensorStackComp Q R).hom ≫
      (tensorStackComp P (tensor Q R)).hom := by
  apply (Iso.eq_inv_comp (tensorStackComp (tensor P Q) R)).2
  apply (Iso.eq_inv_comp (whiskerRightIso (tensorStackComp P Q) (tensorTransformation R))).2
  exact TensorCoherence.tensorStackComp_assoc P Q R

@[reassoc] private theorem functor_associativity_boundary (F : G.pseudofunctor ⟶ H.pseudofunctor)
    (E : H.pseudofunctor ⟶ K.pseudofunctor) (D : K.pseudofunctor ⟶ L.pseudofunctor) :
    (functorStackComparison F).hom ▷ (tensorTransformation (functorBibundle E)) ▷
        (tensorTransformation (functorBibundle D)) ≫
      (Bundle.completeMap F ◁ (functorStackComparison E).hom) ▷ (tensorTransformation (functorBibundle D)) ≫
      (Bundle.completeMap_comp F E).hom ▷ (tensorTransformation (functorBibundle D)) ≫
      Bundle.completeMap (F ≫ E) ◁ (functorStackComparison D).hom ≫
      (Bundle.completeMap_comp (F ≫ E) D).hom ≫
      (Bundle.completeMapFunctor G L).map (Bicategory.associator F E D).hom =
    (Bicategory.associator (tensorTransformation (functorBibundle F))
      (tensorTransformation (functorBibundle E)) (tensorTransformation (functorBibundle D))).hom ≫
      tensorTransformation (functorBibundle F) ◁ (functorStackComparison E).hom ▷
        (tensorTransformation (functorBibundle D)) ≫
      tensorTransformation (functorBibundle F) ◁ Bundle.completeMap E ◁ (functorStackComparison D).hom ≫
      tensorTransformation (functorBibundle F) ◁ (Bundle.completeMap_comp E D).hom ≫
      (functorStackComparison F).hom ▷ Bundle.completeMap (E ≫ D) ≫
      (Bundle.completeMap_comp F (E ≫ D)).hom :=
  associativity_comparison (functorStackComparison F) (functorStackComparison E)
    (functorStackComparison D) (Bundle.completeMap_comp F E) (Bundle.completeMap_comp E D)
    ((Bundle.completeMap_comp (F ≫ E) D).hom ≫
      (Bundle.completeMapFunctor G L).map (Bicategory.associator F E D).hom)
    (Bundle.completeMap_comp F (E ≫ D)).hom (Bundle.completeMap_assoc F E D)

private theorem functor_associativity_context (F : G.pseudofunctor ⟶ H.pseudofunctor)
    (E : H.pseudofunctor ⟶ K.pseudofunctor) (D : K.pseudofunctor ⟶ L.pseudofunctor) :
    (tensorStackComp (tensor (functorBibundle F) (functorBibundle E)) (functorBibundle D)).inv ≫
      whiskerRight (tensorStackComp (functorBibundle F) (functorBibundle E)).inv
        (tensorTransformation (functorBibundle D)) ≫
    (functorStackComparison F).hom ▷ (tensorTransformation (functorBibundle E)) ▷
        (tensorTransformation (functorBibundle D)) ≫
      (Bundle.completeMap F ◁ (functorStackComparison E).hom) ▷ (tensorTransformation (functorBibundle D)) ≫
      (Bundle.completeMap_comp F E).hom ▷ (tensorTransformation (functorBibundle D)) ≫
      Bundle.completeMap (F ≫ E) ◁ (functorStackComparison D).hom ≫
      (Bundle.completeMap_comp (F ≫ E) D).hom ≫
      (Bundle.completeMapFunctor G L).map (Bicategory.associator F E D).hom ≫ (functorStackComparison (F ≫ (E ≫ D))).inv =
    (tensorStackComp (tensor (functorBibundle F) (functorBibundle E)) (functorBibundle D)).inv ≫
      whiskerRight (tensorStackComp (functorBibundle F) (functorBibundle E)).inv
        (tensorTransformation (functorBibundle D)) ≫
    (Bicategory.associator (tensorTransformation (functorBibundle F))
      (tensorTransformation (functorBibundle E)) (tensorTransformation (functorBibundle D))).hom ≫
      tensorTransformation (functorBibundle F) ◁ (functorStackComparison E).hom ▷
        (tensorTransformation (functorBibundle D)) ≫
      tensorTransformation (functorBibundle F) ◁ Bundle.completeMap E ◁ (functorStackComparison D).hom ≫
      tensorTransformation (functorBibundle F) ◁ (Bundle.completeMap_comp E D).hom ≫
      (functorStackComparison F).hom ▷ Bundle.completeMap (E ≫ D) ≫
      (Bundle.completeMap_comp F (E ≫ D)).hom ≫ (functorStackComparison (F ≫ (E ≫ D))).inv := by
  exact congrArg (fun z => (tensorStackComp (tensor (functorBibundle F) (functorBibundle E)) (functorBibundle D)).inv ≫
      whiskerRight (tensorStackComp (functorBibundle F) (functorBibundle E)).inv
        (tensorTransformation (functorBibundle D)) ≫ z)
    (functor_associativity_boundary_assoc F E D (functorStackComparison (F ≫ (E ≫ D))).inv)

private theorem functor_associativity_left_image (F : G.pseudofunctor ⟶ H.pseudofunctor)
    (E : H.pseudofunctor ⟶ K.pseudofunctor) (D : K.pseudofunctor ⟶ L.pseudofunctor) :
    concreteStackAssignment.map (Bibundle.map (functorBibundleComp F E).hom (𝟙 (functorBibundle D))) ≫
      concreteStackAssignment.map (functorBibundleComp (F ≫ E) D).hom ≫
        concreteStackAssignment.map (functorBibundleFunctor.map (Bicategory.associator F E D).hom) =
    (tensorStackComp (tensor (functorBibundle F) (functorBibundle E)) (functorBibundle D)).inv ≫
      whiskerRight (tensorStackComp (functorBibundle F) (functorBibundle E)).inv
        (tensorTransformation (functorBibundle D)) ≫
    (functorStackComparison F).hom ▷ (tensorTransformation (functorBibundle E)) ▷
        (tensorTransformation (functorBibundle D)) ≫
      (Bundle.completeMap F ◁ (functorStackComparison E).hom) ▷ (tensorTransformation (functorBibundle D)) ≫
      (Bundle.completeMap_comp F E).hom ▷ (tensorTransformation (functorBibundle D)) ≫
      Bundle.completeMap (F ≫ E) ◁ (functorStackComparison D).hom ≫
      (Bundle.completeMap_comp (F ≫ E) D).hom ≫
      (Bundle.completeMapFunctor G L).map (Bicategory.associator F E D).hom ≫ (functorStackComparison (F ≫ (E ≫ D))).inv := by
  simp only [tensor_first_map_image, functorBibundleComp_image, functorBibundleMap_image,
    comp_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
    inv_hom_whiskerRight_assoc]

private theorem functor_associativity_right_image (F : G.pseudofunctor ⟶ H.pseudofunctor)
    (E : H.pseudofunctor ⟶ K.pseudofunctor) (D : K.pseudofunctor ⟶ L.pseudofunctor) :
    concreteStackAssignment.map (Bibundle.associator (functorBibundle F) (functorBibundle E) (functorBibundle D)).hom ≫
      concreteStackAssignment.map (Bibundle.map (𝟙 (functorBibundle F)) (functorBibundleComp E D).hom) ≫
        concreteStackAssignment.map (functorBibundleComp F (E ≫ D)).hom =
    (tensorStackComp (tensor (functorBibundle F) (functorBibundle E)) (functorBibundle D)).inv ≫
      whiskerRight (tensorStackComp (functorBibundle F) (functorBibundle E)).inv
        (tensorTransformation (functorBibundle D)) ≫
    (Bicategory.associator (tensorTransformation (functorBibundle F))
      (tensorTransformation (functorBibundle E)) (tensorTransformation (functorBibundle D))).hom ≫
      tensorTransformation (functorBibundle F) ◁ (functorStackComparison E).hom ▷
        (tensorTransformation (functorBibundle D)) ≫
      tensorTransformation (functorBibundle F) ◁ Bundle.completeMap E ◁ (functorStackComparison D).hom ≫
      tensorTransformation (functorBibundle F) ◁ (Bundle.completeMap_comp E D).hom ≫
      (functorStackComparison F).hom ▷ Bundle.completeMap (E ≫ D) ≫
      (Bundle.completeMap_comp F (E ≫ D)).hom ≫ (functorStackComparison (F ≫ (E ≫ D))).inv := by
  simp only [tensor_second_map_image, tensor_associator_image, functorBibundleComp_image,
    whiskerLeft_comp, Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc]
  rw [whisker_exchange_assoc (functorStackComparison F).hom (functorStackComparison (E ≫ D)).inv]
  simp only [whiskerLeft_inv_hom_assoc]

/-- The chosen functor-bibundle compositor preserves the actual associator. -/
@[reassoc] theorem functorBibundle_assoc (F : G.pseudofunctor ⟶ H.pseudofunctor)
    (E : H.pseudofunctor ⟶ K.pseudofunctor) (D : K.pseudofunctor ⟶ L.pseudofunctor) :
    Bibundle.map (functorBibundleComp F E).hom (𝟙 (functorBibundle D)) ≫
      (functorBibundleComp (F ≫ E) D).hom ≫
        functorBibundleFunctor.map (Bicategory.associator F E D).hom =
    (Bibundle.associator (functorBibundle F) (functorBibundle E) (functorBibundle D)).hom ≫
      Bibundle.map (𝟙 (functorBibundle F)) (functorBibundleComp E D).hom ≫
        (functorBibundleComp F (E ≫ D)).hom := by
  apply concreteStackEquivalence.fullyFaithfulFunctor.map_injective
  simp only [CategoryTheory.Functor.map_comp]
  exact (functor_associativity_left_image F E D).trans
    ((functor_associativity_context F E D).trans (functor_associativity_right_image F E D).symm)

/-- The actual functor-bibundle construction, with its existing chosen unit and compositor. -/
def functorBibundlePseudofunctor : TransformationBicategory J ⥤ᵖ SheafGroupoid J where
  obj G := G
  map F := functorBibundle F.hom
  map₂ Γ := functorBibundleFunctor.map Γ.hom
  map₂_id F := functorBibundleFunctor.map_id F.hom
  map₂_comp Γ Δ := functorBibundleFunctor.map_comp Γ.hom Δ.hom
  mapId G := functorBibundleUnit (G := G.toOperations)
  mapComp F E := (functorBibundleComp F.hom E.hom).symm
  map₂_whisker_left := by
    intro G H K F E E' Γ
    apply (Iso.eq_inv_comp (functorBibundleComp F.hom E.hom)).2
    exact (functorBibundleComp_right_naturality F.hom Γ.hom).symm
  map₂_whisker_right := by
    intro G H K F F' Γ E
    apply (Iso.eq_inv_comp (functorBibundleComp F.hom E.hom)).2
    exact (functorBibundleComp_left_naturality Γ.hom E.hom).symm
  map₂_associator := by
    intro G H K L F E D
    apply (Iso.eq_inv_comp (functorBibundleComp (F.hom ≫ E.hom) D.hom)).2
    apply (Iso.eq_inv_comp (whiskerRightIso (B := SheafGroupoid J) (a := G) (b := K) (c := L)
      (functorBibundleComp F.hom E.hom) (functorBibundle D.hom))).2
    exact functorBibundle_assoc F.hom E.hom D.hom
  map₂_left_unitor := by
    intro G H F
    apply (Iso.eq_inv_comp (functorBibundleComp (𝟙 G.toOperations.pseudofunctor) F.hom)).2
    exact (functorBibundle_left_unit F.hom).symm
  map₂_right_unitor := by
    intro G H F
    apply (Iso.eq_inv_comp (functorBibundleComp F.hom (𝟙 H.toOperations.pseudofunctor))).2
    exact (functorBibundle_right_unit F.hom).symm

private theorem tensor_first_comp {P Q R : Bibundle G H} (f : P ⟶ Q) (g : Q ⟶ R) (E : Bibundle H K) :
    Bibundle.map (Map.comp f g) (Map.ident E) = Map.comp (Bibundle.map f (Map.ident E)) (Bibundle.map g (Map.ident E)) :=
  (tensorRightFunctor E).map_comp f g

private theorem tensor_second_comp (P : Bibundle G H) {Q R S : Bibundle H K} (f : Q ⟶ R) (g : R ⟶ S) :
    Bibundle.map (Map.ident P) (Map.comp f g) = Map.comp (Bibundle.map (Map.ident P) f) (Bibundle.map (Map.ident P) g) :=
  (TensorMaps.tensorLeftFunctor P).map_comp f g

private theorem tensor_first_comp_tail {P Q R : Bibundle G H} (f : P ⟶ Q) (g : Q ⟶ R)
    (E : Bibundle H K) {T : Bibundle G K} (k : tensor R E ⟶ T) :
    Map.comp (Bibundle.map (Map.comp f g) (Map.ident E)) k =
      Map.comp (Bibundle.map f (Map.ident E)) (Map.comp (Bibundle.map g (Map.ident E)) k) :=
  (congrArg (fun h => Map.comp h k) (tensor_first_comp f g E)).trans
    (Category.assoc (Bibundle.map f (Map.ident E)) (Bibundle.map g (Map.ident E)) k)

private theorem tensor_second_comp_tail (P : Bibundle G H) {Q R S : Bibundle H K}
    (f : Q ⟶ R) (g : R ⟶ S) {T : Bibundle G K} (k : tensor P S ⟶ T) :
    Map.comp (Bibundle.map (Map.ident P) (Map.comp f g)) k =
      Map.comp (Bibundle.map (Map.ident P) f) (Map.comp (Bibundle.map (Map.ident P) g) k) :=
  (congrArg (fun h => Map.comp h k) (tensor_second_comp P f g)).trans
    (Category.assoc (Bibundle.map (Map.ident P) f) (Bibundle.map (Map.ident P) g) k)

private theorem functorBibundle_compositor_assoc_expanded
    {F : G.pseudofunctor ⟶ H.pseudofunctor} {E : H.pseudofunctor ⟶ K.pseudofunctor}
    {D : K.pseudofunctor ⟶ L.pseudofunctor} {FE : G.pseudofunctor ⟶ K.pseudofunctor}
    {ED : H.pseudofunctor ⟶ L.pseudofunctor} {T : G.pseudofunctor ⟶ L.pseudofunctor}
    (i : F ≫ E ≅ FE) (j : E ≫ D ≅ ED) (l : FE ≫ D ≅ T) (r : F ≫ ED ≅ T)
    (hc : Bicategory.whiskerRight i.hom D ≫ l.hom =
      (Bicategory.associator F E D).hom ≫ Bicategory.whiskerLeft F j.hom ≫ r.hom) :
    Bibundle.map (functorBibundleComp F E).hom (𝟙 (functorBibundle D)) ≫
      Bibundle.map (functorBibundleFunctor.map i.hom) (𝟙 (functorBibundle D)) ≫
      (functorBibundleComp FE D).hom ≫ functorBibundleFunctor.map l.hom =
    (Bibundle.associator (functorBibundle F) (functorBibundle E) (functorBibundle D)).hom ≫
      Bibundle.map (𝟙 (functorBibundle F)) (functorBibundleComp E D).hom ≫
      Bibundle.map (𝟙 (functorBibundle F)) (functorBibundleFunctor.map j.hom) ≫
      (functorBibundleComp F ED).hom ≫ functorBibundleFunctor.map r.hom := by
  have hm : functorBibundleFunctor.map (Bicategory.whiskerRight i.hom D) ≫
      functorBibundleFunctor.map l.hom =
      functorBibundleFunctor.map (Bicategory.associator F E D).hom ≫
        functorBibundleFunctor.map (Bicategory.whiskerLeft F j.hom) ≫ functorBibundleFunctor.map r.hom := by
    rw [← CategoryTheory.Functor.map_comp, hc]
    simp only [CategoryTheory.Functor.map_comp]
  exact (congrArg (fun k => Map.comp
      (Bibundle.map (functorBibundleComp F E).hom (Map.ident (functorBibundle D))) k)
      (functorBibundleComp_left_naturality_assoc i.hom D (functorBibundleFunctor.map l.hom))).trans
    ((congrArg (fun k => Map.comp
      (Bibundle.map (functorBibundleComp F E).hom (Map.ident (functorBibundle D)))
      (Map.comp (functorBibundleComp (F ≫ E) D).hom k)) hm).trans
    ((functorBibundle_assoc_assoc F E D
      (functorBibundleFunctor.map (Bicategory.whiskerLeft F j.hom) ≫ functorBibundleFunctor.map r.hom)).trans
    (congrArg (fun k => Map.comp
      (Bibundle.associator (functorBibundle F) (functorBibundle E) (functorBibundle D)).hom
      (Map.comp (Bibundle.map (Map.ident (functorBibundle F)) (functorBibundleComp E D).hom) k))
      (functorBibundleComp_right_naturality_assoc F j.hom (functorBibundleFunctor.map r.hom)).symm)))


/-- The actual functor-bibundle construction sends any coherent supplied compositors to coherent compositors. -/
theorem functorBibundle_compositor_assoc
    {F : G.pseudofunctor ⟶ H.pseudofunctor} {E : H.pseudofunctor ⟶ K.pseudofunctor}
    {D : K.pseudofunctor ⟶ L.pseudofunctor} {FE : G.pseudofunctor ⟶ K.pseudofunctor}
    {ED : H.pseudofunctor ⟶ L.pseudofunctor} {T : G.pseudofunctor ⟶ L.pseudofunctor}
    (i : F ≫ E ≅ FE) (j : E ≫ D ≅ ED) (l : FE ≫ D ≅ T) (r : F ≫ ED ≅ T)
    (hc : Bicategory.whiskerRight i.hom D ≫ l.hom =
      (Bicategory.associator F E D).hom ≫ Bicategory.whiskerLeft F j.hom ≫ r.hom) :
    Bibundle.map (functorBibundleComp F E ≪≫ functorBibundleModification i).hom (𝟙 (functorBibundle D)) ≫
      (functorBibundleComp FE D ≪≫ functorBibundleModification l).hom =
    (Bibundle.associator (functorBibundle F) (functorBibundle E) (functorBibundle D)).hom ≫
      Bibundle.map (𝟙 (functorBibundle F)) (functorBibundleComp E D ≪≫ functorBibundleModification j).hom ≫
      (functorBibundleComp F ED ≪≫ functorBibundleModification r).hom := by
  exact (tensor_first_comp_tail (functorBibundleComp F E).hom
      (functorBibundleModification i).hom (functorBibundle D)
      (functorBibundleComp FE D ≪≫ functorBibundleModification l).hom).trans
    ((functorBibundle_compositor_assoc_expanded i j l r hc).trans
    (congrArg (fun k => Map.comp
      (Bibundle.associator (functorBibundle F) (functorBibundle E) (functorBibundle D)).hom k)
      (tensor_second_comp_tail (functorBibundle F) (functorBibundleComp E D).hom
        (functorBibundleModification j).hom
        (functorBibundleComp F ED ≪≫ functorBibundleModification r).hom)).symm)

end SquareKit.SheafGroupoid.Bibundle
