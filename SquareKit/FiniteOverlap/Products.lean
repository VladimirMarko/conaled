import Mathlib.CategoryTheory.Pi.Basic
import SquareKit.PseudofunctorMapping

/-! Products of bicategories and strict reindexing. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section
namespace SquareKit.FiniteOverlap

namespace IndexedProduct
open CategoryTheory Bicategory
universe s u v w
variable {I : Type s} (B : I → Type u) [∀ i, Bicategory.{w,v} (B i)]

local instance categoryStruct : CategoryStruct (∀ i, B i) where
  Hom x y := ∀ i, x i ⟶ y i
  id x i := 𝟙 (x i)
  comp f g i := f i ≫ g i

local instance bicategory : Bicategory (∀ i, B i) where
  homCategory x y := CategoryTheory.pi (fun i => x i ⟶ y i)
  whiskerLeft f _ _ η i := f i ◁ η i
  whiskerRight η h i := η i ▷ h i
  associator f g h := Pi.isoMk (fun i => α_ (f i) (g i) (h i))
  leftUnitor f := Pi.isoMk (fun i => λ_ (f i))
  rightUnitor f := Pi.isoMk (fun i => ρ_ (f i))
  whiskerLeft_id f g := funext (fun i => whiskerLeft_id (f i) (g i))
  whiskerLeft_comp := by intros; funext i; exact whiskerLeft_comp _ _ _
  id_whiskerLeft η := funext (fun i => id_whiskerLeft (η i))
  comp_whiskerLeft := by intros; funext i; exact comp_whiskerLeft _ _ _
  id_whiskerRight f g := funext (fun i => id_whiskerRight (f i) (g i))
  comp_whiskerRight η θ h := funext (fun i => comp_whiskerRight (η i) (θ i) (h i))
  whiskerRight_id η := funext (fun i => whiskerRight_id (η i))
  whiskerRight_comp η g h := funext (fun i => whiskerRight_comp (η i) (g i) (h i))
  whisker_assoc := by intros; funext i; exact whisker_assoc _ _ _
  whisker_exchange η θ := funext (fun i => whisker_exchange (η i) (θ i))
  pentagon f g h k := funext (fun i => pentagon (f i) (g i) (h i) (k i))
  triangle f g := funext (fun i => triangle (f i) (g i))

def evaluation (i : I) : StrictPseudofunctor (∀ i, B i) (B i) := .mk'
  { obj x := x i
    map f := f i
    map₂ η := η i }

theorem cells_detected {x y : ∀ i, B i} {f g : x ⟶ y} (η θ : f ⟶ g)
    (h : ∀ i, (evaluation B i).map₂ η = (evaluation B i).map₂ θ) : η = θ := funext h

def reindex {J : Type s} (h : J → I) : StrictPseudofunctor (∀ i, B i) (∀ j, B (h j)) := .mk'
  { obj x j := x (h j)
    map f j := f (h j)
    map₂ η j := η (h j) }

variable {A : Type u} [Bicategory.{w,v} A]
def assemble (F : ∀ i, Pseudofunctor A (B i)) : Pseudofunctor A (∀ i, B i) where
  obj x i := (F i).obj x
  map f i := (F i).map f
  map₂ η i := (F i).map₂ η
  mapId x := Pi.isoMk (fun i => (F i).mapId x)
  mapComp f g := Pi.isoMk (fun i => (F i).mapComp f g)
  map₂_id f := funext (fun i => (F i).map₂_id f)
  map₂_comp η θ := funext (fun i => (F i).map₂_comp η θ)
  map₂_whisker_left := by intros; funext i; exact (F i).map₂_whisker_left _ _
  map₂_whisker_right η h := funext (fun i => (F i).map₂_whisker_right η h)
  map₂_associator f g h := funext (fun i => (F i).map₂_associator f g h)
  map₂_left_unitor f := funext (fun i => (F i).map₂_left_unitor f)
  map₂_right_unitor f := funext (fun i => (F i).map₂_right_unitor f)

theorem assemble_evaluation (F : ∀ i, Pseudofunctor A (B i)) (i : I) :
    (assemble B F).comp (evaluation B i).toPseudofunctor = F i := by
  dsimp only [Pseudofunctor.comp, assemble, evaluation]
  conv_rhs => rw [show F i = {F i with mapId := (F i).mapId, mapComp := (F i).mapComp} from rfl]
  congr 1
  · funext x
    apply Iso.ext
    change ((F i).mapId x).hom ≫ 𝟙 _ = _
    exact Category.comp_id _
  · funext x y z f g
    apply Iso.ext
    change ((F i).mapComp f g).hom ≫ 𝟙 _ = _
    exact Category.comp_id _

end IndexedProduct

-- The carrier is an ordinary dependent function type. Keep the product
-- structure local to users of this presentation.
attribute [scoped instance] IndexedProduct.categoryStruct IndexedProduct.bicategory

namespace IndexedProduct
open CategoryTheory Bicategory
variable {I : Type} {B : I → Type} [∀ i, Bicategory.{0,0} (B i)]
variable {w x y z : ∀ i, B i}
@[simp] theorem whiskerLeft_apply (f : x ⟶ y) {g h : y ⟶ z} (η : g ⟶ h) (i : I) :
    (f ◁ η) i = f i ◁ η i := rfl
@[simp] theorem whiskerRight_apply {f g : x ⟶ y} (η : f ⟶ g) (h : y ⟶ z) (i : I) :
    (η ▷ h) i = η i ▷ h i := rfl
@[simp] theorem associator_hom_apply (f : w ⟶ x) (g : x ⟶ y) (h : y ⟶ z) (i : I) :
    (α_ f g h).hom i = (α_ (f i) (g i) (h i)).hom := rfl
@[simp] theorem associator_inv_apply (f : w ⟶ x) (g : x ⟶ y) (h : y ⟶ z) (i : I) :
    (α_ f g h).inv i = (α_ (f i) (g i) (h i)).inv := rfl
@[simp] theorem leftUnitor_hom_apply (f : x ⟶ y) (i : I) :
    (λ_ f).hom i = (λ_ (f i)).hom := rfl
@[simp] theorem leftUnitor_inv_apply (f : x ⟶ y) (i : I) :
    (λ_ f).inv i = (λ_ (f i)).inv := rfl
@[simp] theorem rightUnitor_hom_apply (f : x ⟶ y) (i : I) :
    (ρ_ f).hom i = (ρ_ (f i)).hom := rfl
@[simp] theorem rightUnitor_inv_apply (f : x ⟶ y) (i : I) :
    (ρ_ f).inv i = (ρ_ (f i)).inv := rfl
end IndexedProduct

end SquareKit.FiniteOverlap
