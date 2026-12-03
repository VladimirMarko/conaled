import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
import Mathlib.CategoryTheory.Enriched.FunctorCategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Yoneda
import Mathlib.CategoryTheory.Limits.IsConnected
/-! Raw simplicial presheaf mappings, enriched Yoneda and comparison with native ends.
The mapping objects retain all simplicial degrees; no Kan or localization claim is made. -/
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite
universe a b v
namespace SquareKit.SimplicialPresheaf
variable {C : Type a} [Category.{b} C]
/-- Simplicial presheaves with independent index, hom and coefficient universes. -/
abbrev PSh := Cᵒᵖ ⥤ SSet.{max a b v}
/-- The lifted representable, discrete in the simplicial direction. -/
def repr (X : C) : PSh.{a,b,v} (C := C) :=
  uliftYoneda.{max a v}.obj X ⋙ Functor.const SimplexCategoryᵒᵖ
/-- The discrete representables form a fully faithful functor. -/
def reprFunctor : C ⥤ PSh.{a,b,v} (C := C) :=
  uliftYoneda.{max a v} ⋙
    (Functor.whiskeringRight Cᵒᵖ (Type (max a b v)) SSet).obj
      (Functor.const SimplexCategoryᵒᵖ)

instance : (reprFunctor (C := C)).Faithful := by
  let : IsConnected SimplexCategoryᵒᵖ := isConnected_of_hasInitial _
  unfold reprFunctor
  infer_instance
instance : (reprFunctor (C := C)).Full := by
  let : IsConnected SimplexCategoryᵒᵖ := isConnected_of_hasInitial _
  unfold reprFunctor
  infer_instance

/-- The native simplicial-object enriched hom, exposed on uncurried presheaves. -/
abbrev mapping (F G : PSh.{a,b,v} (C := C)) : SSet.{max a b v} :=
  F.flip.functorHom G.flip

/-- Evaluation at the identity in each simplicial degree. -/
def evaluate (X : C) (F : PSh.{a,b,v} (C := C)) : mapping (repr X) F ⟶ F.obj (op X) where
  app n := ↾fun t ↦ uliftYonedaEquiv.{max a v} (X := X) (t.app n (𝟙 n))
  naturality n m f := by
    ext t
    have h := congrArg (fun k ↦ (k.app (op X)) (ULift.up (𝟙 X)))
      (t.naturality f (𝟙 n))
    simpa [mapping, Functor.functorHom, Functor.homObjFunctor, repr,
      uliftYonedaEquiv] using h

/-- Extend a simplex to a parameterized natural transformation by Yoneda. -/
def extend (X : C) (F : PSh.{a,b,v} (C := C)) : F.obj (op X) ⟶ mapping (repr X) F where
  app n := ↾fun x ↦
    { app m f := (uliftYonedaEquiv.{max a v} (X := X)).symm ((F.obj (op X)).map f x)
      naturality {m l} g f := by
        ext Y h
        simp [repr, uliftYonedaEquiv, ← NatTrans.naturality_apply] }

  naturality n m f := by
    ext x k g Y h
    simp [mapping, Functor.functorHom, Functor.homObjFunctor]

/-- Enriched representable evaluation, as a simplicial isomorphism. -/
def yonedaIso (X : C) (F : PSh.{a,b,v} (C := C)) : mapping (repr X) F ≅ F.obj (op X) where
  hom := evaluate X F
  inv := extend X F
  hom_inv_id := by
    ext n : 3
    funext t
    apply Functor.HomObj.ext
    funext m f
    have h := t.naturality f (𝟙 n)
    dsimp [repr] at h
    change (uliftYonedaEquiv.{max a v} (X := X) (F := F.flip.obj m)).symm
      ((F.obj (op X)).map f (uliftYonedaEquiv.{max a v} (X := X) (t.app n (𝟙 n)))) = t.app m f
    apply (uliftYonedaEquiv.{max a v} (X := X) (F := F.flip.obj m)).injective
    simpa [uliftYonedaEquiv, repr] using
      (congrArg (fun k ↦ (k.app (op X)) (ULift.up (𝟙 X))) h).symm
  inv_hom_id := by
    ext n x
    simp [evaluate, extend, uliftYonedaEquiv]


open Limits Enriched.FunctorCategory
/-- The alternative native enriched functor-category end. -/
noncomputable abbrev direct (F G : PSh.{a,b,v} (C := C)) := enrichedHom SSet F G

/-- Evaluate a parameterized presheaf map at one test object. -/
def component (F G : PSh.{a,b,v} (C := C)) (U : Cᵒᵖ) :
    mapping F G ⟶ (F.obj U ⟶[SSet] G.obj U) where
  app n := ↾fun t ↦
    { app m f := (t.app m f).app U
      naturality {m l} g f := by
        exact congrArg (fun k ↦ k.app U) (t.naturality g f) }
  naturality n m f := by
    ext t
    rfl

lemma whiskerLeft_apply {A B D : SSet.{v}} (g : B ⟶ D) (n m : SimplexCategoryᵒᵖ)
    (t : (A.functorHom B).obj n) (f : n ⟶ m) :
    ((eHomWhiskerLeft SSet A g).app n t).app m f = t.app m f ≫ g.app m := rfl
lemma whiskerRight_apply {A B D : SSet.{v}} (g : A ⟶ B) (n m : SimplexCategoryᵒᵖ)
    (t : (B.functorHom D).obj n) (f : n ⟶ m) :
    ((eHomWhiskerRight SSet g D).app n t).app m f = g.app m ≫ t.app m f := rfl

/-- The canonical map to the end of pointwise mapping objects. -/
noncomputable def toDirect (F G : PSh.{a,b,v} (C := C)) : mapping F G ⟶ direct F G :=
  end_.lift (component F G) (fun U V f ↦ by
    ext n t
    apply Functor.HomObj.ext
    funext m g
    change (t.app m g).app U ≫ (G.map f).app m =
      (F.map f).app m ≫ (t.app m g).app V
    exact ((t.app m g).naturality f).symm)

@[reassoc (attr := simp)]
lemma toDirect_π (F G : PSh.{a,b,v} (C := C)) (U : Cᵒᵖ) :
    toDirect F G ≫ enrichedHomπ SSet F G U = component F G U := end_.lift_π _ _ _

/-- Assemble a compatible family of pointwise mappings. -/
noncomputable def fromDirect (F G : PSh.{a,b,v} (C := C)) : direct F G ⟶ mapping F G where
  app n := ↾fun t ↦
    { app m f :=
        { app U := ((enrichedHomπ SSet F G U).app n t).app m f
          naturality U V g := by
            have h := enrichedHom_condition SSet F G g
            have h' := congrArg (fun k ↦ (k.app n t).app m f) h
            simpa only [Functor.flip, NatTrans.comp_app, types_comp_apply, whiskerLeft_apply,
              whiskerRight_apply] using h'.symm }
      naturality {m l} g f := by
        ext U x
        exact congr($(((enrichedHomπ SSet F G U).app n t).naturality g f) x) }
  naturality n m f := by
    ext t k g U x
    have h := congrArg (fun z ↦ (z t).app k g)
      ((enrichedHomπ SSet F G U).naturality f)
    exact congr($h x)

/-- The two native constructions agree on full mapping simplicial sets. -/
noncomputable def comparison (F G : PSh.{a,b,v} (C := C)) : mapping F G ≅ direct F G where
  hom := toDirect F G
  inv := fromDirect F G
  hom_inv_id := by
    ext n t m f U x
    change (((enrichedHomπ SSet F G U).app n
      ((toDirect F G).app n t)).app m f) x = _
    rw [← types_comp_apply, ← NatTrans.comp_app]
    simp only [toDirect, enrichedHomπ, end_.lift_π]
    rfl
  inv_hom_id := by
    apply end_.hom_ext
    intro U
    simp only [toDirect, Category.assoc, end_.lift_π, Category.id_comp]
    ext n t
    apply Functor.HomObj.ext
    rfl

/-- Enriched Yoneda recovered through the direct end presentation. -/
noncomputable def directYoneda (X : C) (F : PSh.{a,b,v} (C := C)) :
    direct (repr X) F ≅ F.obj (op X) := (comparison _ _).symm ≪≫ yonedaIso X F


open MonoidalCategory
open scoped Simplicial

/-- Every simplicial degree of an arbitrary constant coefficient is recovered. -/
noncomputable def constantIso (X : C) (K : SSet.{max a b v}) :
    mapping (repr X) ((Functor.const Cᵒᵖ).obj K) ≅ K := yonedaIso X _
/-- The same constant-coefficient recovery through native ends. -/
noncomputable def constantDirectIso (X : C) (K : SSet.{max a b v}) :
    direct (repr X) ((Functor.const Cᵒᵖ).obj K) ≅ K := directYoneda X _

/-- The interval edge retained by enriched representable evaluation. -/
noncomputable def edge (X : C) :
    (mapping (repr X) ((Functor.const Cᵒᵖ).obj Δ[1])).obj (op ⦋1⦌) :=
  (constantIso X Δ[1]).inv.app _ (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))

lemma edge_observation (X : C) :
    (constantIso X Δ[1]).hom.app _ (edge X) = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
  simp [edge, ← types_comp_apply, ← NatTrans.comp_app]

lemma edge_nondegenerate (X : C) : edge X ∈
    (mapping (repr X) ((Functor.const Cᵒᵖ).obj Δ[1])).nonDegenerate 1 := by
  rw [← SSet.nonDegenerate_iff_of_mono (constantIso X Δ[1]).hom, edge_observation,
    SSet.stdSimplex.objEquiv_symm_mem_nonDegenerate_iff_mono]
  infer_instance

theorem comparison_comp (F G H : PSh.{a,b,v} (C := C)) :
    SimplicialCategory.sHomComp F.flip G.flip H.flip ≫ toDirect F H =
      (toDirect F G ⊗ₘ toDirect G H) ≫ enrichedComp SSet F G H := by
  apply end_.hom_ext (F := diagram SSet F H)
  intro U
  rw [Category.assoc, toDirect_π, Category.assoc, enrichedComp_π,
    ← Category.assoc, tensorHom_comp_tensorHom]
  rw [toDirect_π, toDirect_π]
  ext n t
  apply Functor.HomObj.ext
  rfl

/-- Postcomposition in the native mapping object. -/
def post {F G H : PSh.{a,b,v} (C := C)} (g : G ⟶ H) : mapping F G ⟶ mapping F H :=
  eHomWhiskerLeft SSet F.flip ((flipFunctor _ _ _).map g)

/-- Precomposition in the native mapping object. -/
def pre {F G H : PSh.{a,b,v} (C := C)} (g : F ⟶ G) : mapping G H ⟶ mapping F H :=
  eHomWhiskerRight SSet ((flipFunctor _ _ _).map g) H.flip

theorem evaluate_post (X : C) {F G : PSh.{a,b,v} (C := C)} (g : F ⟶ G) :
    post g ≫ evaluate X G = evaluate X F ≫ g.app (op X) := by
  ext n t
  rfl

/-- The map of discrete representables induced by a source morphism. -/
def reprMap {X Y : C} (f : X ⟶ Y) : repr.{a,b,v} X ⟶ repr Y :=
  Functor.whiskerRight (uliftYoneda.{max a v}.map f) (Functor.const SimplexCategoryᵒᵖ)

theorem evaluate_pre {X Y : C} (f : X ⟶ Y) (F : PSh.{a,b,v} (C := C)) :
    pre (reprMap f) ≫ evaluate X F = evaluate Y F ≫ F.map f.op := by
  ext n t
  change (t.app n (𝟙 n)).app (op X) (ULift.up ((𝟙 X) ≫ f)) =
    (F.map f.op).app n ((t.app n (𝟙 n)).app (op Y) (ULift.up (𝟙 Y)))
  simpa [repr, uliftYoneda] using
    congr($((t.app n (𝟙 n)).naturality f.op) (ULift.up (𝟙 Y)))


/-- The interval edge retained by the direct-end presentation. -/
noncomputable def directEdge (X : C) :
    (direct (repr X) ((Functor.const Cᵒᵖ).obj Δ[1])).obj (op ⦋1⦌) :=
  (constantDirectIso X Δ[1]).inv.app _ (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))

lemma directEdge_observation (X : C) :
    (constantDirectIso X Δ[1]).hom.app _ (directEdge X) =
      SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
  simp [directEdge]

lemma directEdge_nondegenerate (X : C) : directEdge X ∈
    (direct (repr X) ((Functor.const Cᵒᵖ).obj Δ[1])).nonDegenerate 1 := by
  rw [← SSet.nonDegenerate_iff_of_mono (constantDirectIso X Δ[1]).hom,
    directEdge_observation, SSet.stdSimplex.objEquiv_symm_mem_nonDegenerate_iff_mono]
  infer_instance
end SquareKit.SimplicialPresheaf
