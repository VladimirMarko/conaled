import SquareKit.SmoothNativeAnafunctorComposition

/-! Bicategorical structure on the actual smooth cover spans. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SquareKit.SmoothNativeAnafunctor.BicategoryLift
open CategoryTheory Bicategory
universe u v w u' v' w'
variable {B : Type u} [CategoryStruct.{v} B] [∀ a b : B, Category.{w} (a ⟶ b)]
  {C : Type u'} [Bicategory.{w',v'} C]

/-- Local full faithfulness and chosen comparisons; coherence is derived below. -/
structure Data where
  obj : B → C
  hom : ∀ a b : B, (a ⟶ b) ⥤ (obj a ⟶ obj b)
  fullyFaithful : ∀ a b, (hom a b).FullyFaithful
  unit : ∀ a, (hom a a).obj (𝟙 a) ≅ 𝟙 (obj a)
  comp : ∀ {a b c} (f : a ⟶ b) (g : b ⟶ c),
    (hom a b).obj f ≫ (hom b c).obj g ≅ (hom a c).obj (f ≫ g)

variable (D : Data (B := B) (C := C))

def whiskerLeft {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) : f ≫ g ⟶ f ≫ h :=
  (D.fullyFaithful a c).preimage
    ((D.comp f g).inv ≫ (D.hom a b).obj f ◁ (D.hom b c).map η ≫ (D.comp f h).hom)

def whiskerRight {a b c : B} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) : f ≫ h ⟶ g ≫ h :=
  (D.fullyFaithful a c).preimage
    ((D.comp f h).inv ≫ (D.hom a b).map η ▷ (D.hom b c).obj h ≫ (D.comp g h).hom)

def associator {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (f ≫ g) ≫ h ≅ f ≫ g ≫ h :=
  (D.fullyFaithful a d).preimageIso
    ((D.comp (f ≫ g) h).symm ≪≫
      whiskerRightIso (D.comp f g).symm ((D.hom c d).obj h) ≪≫
      Bicategory.associator ((D.hom a b).obj f) ((D.hom b c).obj g) ((D.hom c d).obj h) ≪≫
      whiskerLeftIso ((D.hom a b).obj f) (D.comp g h) ≪≫ D.comp f (g ≫ h))

def leftUnitor {a b : B} (f : a ⟶ b) : 𝟙 a ≫ f ≅ f :=
  (D.fullyFaithful a b).preimageIso ((D.comp (𝟙 a) f).symm ≪≫
    whiskerRightIso (D.unit a) ((D.hom a b).obj f) ≪≫ Bicategory.leftUnitor ((D.hom a b).obj f))

def rightUnitor {a b : B} (f : a ⟶ b) : f ≫ 𝟙 b ≅ f :=
  (D.fullyFaithful a b).preimageIso ((D.comp f (𝟙 b)).symm ≪≫
    whiskerLeftIso ((D.hom a b).obj f) (D.unit b) ≪≫ Bicategory.rightUnitor ((D.hom a b).obj f))

theorem whiskerLeft_id {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    whiskerLeft D f (𝟙 g) = 𝟙 (f ≫ g) := by
  apply (D.fullyFaithful a c).map_injective
  simp [whiskerLeft]

theorem whiskerLeft_comp {a b c : B} (f : a ⟶ b) {g h i : b ⟶ c} (η : g ⟶ h) (θ : h ⟶ i) :
    whiskerLeft D f (η ≫ θ) = whiskerLeft D f η ≫ whiskerLeft D f θ := by
  apply (D.fullyFaithful a c).map_injective
  simp [whiskerLeft, Category.assoc]

theorem id_whiskerRight {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    whiskerRight D (𝟙 f) g = 𝟙 (f ≫ g) := by
  apply (D.fullyFaithful a c).map_injective
  simp [whiskerRight]

theorem comp_whiskerRight {a b c : B} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) (i : b ⟶ c) :
    whiskerRight D (η ≫ θ) i = whiskerRight D η i ≫ whiskerRight D θ i := by
  apply (D.fullyFaithful a c).map_injective
  simp [whiskerRight, Category.assoc]

theorem whisker_exchange {a b c : B} {f g : a ⟶ b} {h i : b ⟶ c} (η : f ⟶ g) (θ : h ⟶ i) :
    whiskerLeft D f θ ≫ whiskerRight D η i = whiskerRight D η h ≫ whiskerLeft D g θ := by
  apply (D.fullyFaithful a c).map_injective
  simp only [CategoryTheory.Functor.map_comp, whiskerLeft, whiskerRight,
    CategoryTheory.Functor.FullyFaithful.map_preimage, Category.assoc, Iso.hom_inv_id_assoc]
  rw [Bicategory.whisker_exchange_assoc]

theorem id_whiskerLeft {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    whiskerLeft D (𝟙 a) η = (leftUnitor D f).hom ≫ η ≫ (leftUnitor D g).inv := by
  apply (D.fullyFaithful a b).map_injective
  simp [whiskerLeft, leftUnitor, Category.assoc]
  bicategory
  simp
  rw [← Bicategory.leftUnitor_naturality_assoc]
  simp only [Iso.hom_inv_id_assoc]
  rw [← Bicategory.whisker_exchange_assoc]
  simp

theorem whiskerRight_id {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    whiskerRight D η (𝟙 b) = (rightUnitor D f).hom ≫ η ≫ (rightUnitor D g).inv := by
  apply (D.fullyFaithful a b).map_injective
  simp [whiskerRight, rightUnitor, Category.assoc]
  bicategory
  simp
  rw [← Bicategory.rightUnitor_naturality_assoc]
  simp only [Iso.hom_inv_id_assoc]
  rw [Bicategory.whisker_exchange_assoc]
  simp

theorem comp_whiskerLeft {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) {h h' : c ⟶ d} (η : h ⟶ h') :
    whiskerLeft D (f ≫ g) η =
      (associator D f g h).hom ≫ whiskerLeft D f (whiskerLeft D g η) ≫ (associator D f g h').inv := by
  apply (D.fullyFaithful a d).map_injective
  simp [whiskerLeft, associator, Category.assoc]
  bicategory
  simp
  rw [← Bicategory.associator_naturality_right_assoc]
  simp only [Iso.hom_inv_id_assoc]
  rw [← Bicategory.whisker_exchange_assoc]
  simp

theorem whiskerRight_comp {a b c d : B} {f f' : a ⟶ b} (η : f ⟶ f') (g : b ⟶ c) (h : c ⟶ d) :
    whiskerRight D η (g ≫ h) =
      (associator D f g h).inv ≫ whiskerRight D (whiskerRight D η g) h ≫ (associator D f' g h).hom := by
  apply (D.fullyFaithful a d).map_injective
  simp [whiskerRight, associator, Category.assoc]
  bicategory
  simp
  rw [← Bicategory.associator_inv_naturality_left_assoc]
  simp only [Iso.inv_hom_id_assoc]
  rw [Bicategory.whisker_exchange_assoc]
  simp

theorem whisker_assoc {a b c d : B} (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g') (h : c ⟶ d) :
    whiskerRight D (whiskerLeft D f η) h =
      (associator D f g h).hom ≫ whiskerLeft D f (whiskerRight D η h) ≫ (associator D f g' h).inv := by
  apply (D.fullyFaithful a d).map_injective
  simp [whiskerLeft, whiskerRight, associator, Category.assoc]

theorem pentagon {a b c d e : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) :
    whiskerRight D (associator D f g h).hom i ≫ (associator D f (g ≫ h) i).hom ≫
      whiskerLeft D f (associator D g h i).hom =
    (associator D (f ≫ g) h i).hom ≫ (associator D f g (h ≫ i)).hom := by
  apply (D.fullyFaithful a e).map_injective
  simp [whiskerLeft, whiskerRight, associator, Category.assoc]
  bicategory
  simp
  rw [Bicategory.associator_naturality_left_assoc,
    ← Bicategory.associator_naturality_right_assoc, ← Bicategory.whisker_exchange_assoc]

theorem triangle {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (associator D f (𝟙 b) g).hom ≫ whiskerLeft D f (leftUnitor D g).hom =
      whiskerRight D (rightUnitor D f).hom g := by
  apply (D.fullyFaithful a c).map_injective
  simp [whiskerLeft, whiskerRight, associator, leftUnitor, rightUnitor, Category.assoc]

/-- Derive the complete bicategory structure from local full faithfulness and the chosen comparisons. -/
def bicategory : Bicategory B where
  toCategoryStruct := inferInstance
  homCategory _ _ := inferInstance
  whiskerLeft := whiskerLeft D
  whiskerRight := whiskerRight D
  associator := associator D
  leftUnitor := leftUnitor D
  rightUnitor := rightUnitor D
  whiskerLeft_id := whiskerLeft_id D
  whiskerLeft_comp := whiskerLeft_comp D
  id_whiskerLeft := id_whiskerLeft D
  comp_whiskerLeft := comp_whiskerLeft D
  id_whiskerRight := id_whiskerRight D
  comp_whiskerRight := comp_whiskerRight D
  whiskerRight_id := whiskerRight_id D
  whiskerRight_comp := whiskerRight_comp D
  whisker_assoc := whisker_assoc D
  whisker_exchange := whisker_exchange D
  pentagon := pentagon D
  triangle := triangle D

/-- The same chosen comparisons define a pseudofunctor to the original bicategory. -/
def pseudofunctor : letI := bicategory D; B ⥤ᵖ C := by
  letI := bicategory D
  exact {
    obj := D.obj
    map {a b} f := (D.hom a b).obj f
    map₂ {a b} {f g} η := (D.hom a b).map η
    map₂_id f := (D.hom _ _).map_id f
    map₂_comp η θ := (D.hom _ _).map_comp η θ
    mapId := D.unit
    mapComp f g := (D.comp f g).symm
    map₂_whisker_left := by
      intro a b c f g h η
      change (D.hom a c).map (whiskerLeft D f η) = _
      simp [whiskerLeft, Category.assoc]
    map₂_whisker_right := by
      intro a b c f g η h
      change (D.hom a c).map (whiskerRight D η h) = _
      simp [whiskerRight, Category.assoc]
    map₂_associator := by
      intro a b c d f g h
      change (D.hom a d).map (associator D f g h).hom = _
      simp [associator, Category.assoc]
    map₂_left_unitor := by
      intro a b f
      change (D.hom a b).map (leftUnitor D f).hom = _
      simp [leftUnitor, Category.assoc]
    map₂_right_unitor := by
      intro a b f
      change (D.hom a b).map (rightUnitor D f).hom = _
      simp [rightUnitor, Category.assoc] }

end SquareKit.SmoothNativeAnafunctor.BicategoryLift

namespace SquareKit.SmoothNativeAnafunctor
open CategoryTheory Bicategory ManifoldRealization SmoothNativeGroupoid
open scoped Manifold ContDiff CategoryTheory.Pseudofunctor.StrongTrans

/-- A native presentation contains only its manifolds, primitive groupoid operations, and smooth geometry. -/
structure Presentation where
  dimension : ℕ
  Objects : Type
  Arrows : Type
  [objectTopology : TopologicalSpace Objects]
  [objectCharts : ChartedSpace (Space dimension) Objects]
  [objectManifold : IsManifold (modelWithCorners dimension) ∞ Objects]
  [arrowTopology : TopologicalSpace Arrows]
  [arrowCharts : ChartedSpace (Space dimension) Arrows]
  [arrowManifold : IsManifold (modelWithCorners dimension) ∞ Arrows]
  operations : Operations Objects Arrows
  [laws : operations.Laws]
  geometry : operations.Geometry (n := dimension)

attribute [instance] Presentation.objectTopology Presentation.objectCharts Presentation.objectManifold
  Presentation.arrowTopology Presentation.arrowCharts Presentation.arrowManifold Presentation.laws

namespace Presentation

def realization (P : Presentation) : SquareKit.SheafGroupoid SmoothOpenSite.topology :=
  ⟨Realization.operations P.operations P.geometry,inferInstance⟩

instance categoryStruct : CategoryStruct Presentation where
  Hom P Q := Span (m := P.dimension) (n := Q.dimension) P.operations P.geometry Q.operations
  id P := Composition.identity P.operations P.geometry
  comp {P Q R} S T := Composition.span P.operations P.geometry Q.operations Q.geometry R.operations S T

instance homCategory (P Q : Presentation) : Category (P ⟶ Q) :=
  mappingCategory P.operations P.geometry Q.operations Q.geometry

/-- The geometric comparison data uses the actual pullback-span composition and identity cover. -/
def comparisonData : BicategoryLift.Data (B := Presentation)
    (C := SquareKit.SheafGroupoid SmoothOpenSite.topology) where
  obj := realization
  hom P Q := Comparison.sheafMappingFunctor P.operations P.geometry Q.operations Q.geometry
  fullyFaithful P Q := Comparison.sheafMappingFullyFaithful P.operations P.geometry Q.operations Q.geometry
  unit P := Composition.identityComparison P.operations P.geometry
  comp {P Q R} S T := Composition.tensorComparison P.operations P.geometry Q.operations Q.geometry
    R.operations S T R.geometry

instance bicategory : Bicategory Presentation := BicategoryLift.bicategory comparisonData

/-- Realization sends actual smooth cover-span composition to the balanced tensor coherently. -/
def toBibundle : Presentation ⥤ᵖ SquareKit.SheafGroupoid SmoothOpenSite.topology :=
  BicategoryLift.pseudofunctor comparisonData

/-- The coherent stack interpretation uses the actual tensor-stack pseudofunctor. -/
def toStack := toBibundle.comp SheafGroupoid.Bibundle.tensorPseudofunctor

/-- Every mapping category retains the explicit total-space recovery equivalence. -/
def homEquivalence (P Q : Presentation) : (P ⟶ Q) ≌ (toBibundle.obj P ⟶ toBibundle.obj Q) :=
  ObjectComparison.mappingEquivalence P.operations P.geometry Q.operations Q.geometry

theorem homEquivalence_functor (P Q : Presentation) :
    (homEquivalence P Q).functor = toBibundle.mapFunctor P Q := rfl

end Presentation
end SquareKit.SmoothNativeAnafunctor
