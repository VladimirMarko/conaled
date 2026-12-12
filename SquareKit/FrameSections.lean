import SquareKit.SheafAssociatedBundleMaps
import Mathlib.CategoryTheory.SingleObj

/-! Descent along the arrows of a small category. The bottom topology isolates
arrow compatibility. Regularity of fields on object charts is checked separately. -/
noncomputable section
namespace SquareKit.FrameSections
open CategoryTheory SheafAssociatedBundle
variable {C G V : Type} [Category.{0} C] [Group G]

abbrev base (C : Type) [Category.{0} C] : Sheaf (⊥ : GrothendieckTopology C) Type :=
  ⟨(Functor.const Cᵒᵖ).obj Unit, Presheaf.isSheaf_bot _⟩

abbrev group (C G : Type) [Category.{0} C] [Group G] :
    Sheaf (⊥ : GrothendieckTopology C) GrpCat :=
  ⟨(Functor.const Cᵒᵖ).obj (GrpCat.of G), Presheaf.isSheaf_bot _⟩

abbrev fiber (C V : Type) [Category.{0} C] : Sheaf (⊥ : GrothendieckTopology C) Type :=
  ⟨(Functor.const Cᵒᵖ).obj V, Presheaf.isSheaf_bot _⟩

variable (D : C ⥤ SingleObj G)

/-- A frame here maps from local coordinates to model coordinates. -/
def frames : SplitSheaf.Ty (base C) where
  family := {
    obj _ := G
    map f := TypeCat.ofHom (fun p => p * (D.map f.hom.unop : G))
    map_id x := by
      apply ConcreteCategory.hom_ext
      intro p
      change p * (D.map (𝟙 x.obj.unop) : G) = p
      rw [D.map_id]
      exact mul_one p
    map_comp f g := by
      apply ConcreteCategory.hom_ext
      intro p
      change p * (D.map (g.hom.unop ≫ f.hom.unop) : G) = p * D.map f.hom.unop * D.map g.hom.unop
      rw [D.map_comp]
      exact (mul_assoc _ _ _).symm }
  isSheaf := Presheaf.isSheaf_bot _

def torsor : SheafTorsor.Torsor (group C G) (base C) where
  family := frames D
  act _ := fun (g p : G) => g * p
  one_act _ := (one_mul : ∀ p : G, 1 * p = p)
  mul_act _ := (mul_assoc : ∀ g h p : G, g * h * p = g * (h * p))
  natural f g p := mul_assoc (g : G) (p : G) (D.map f.hom.unop : G)
  principal _ p q := by
    change G at p q
    exact ⟨q * p⁻¹, inv_mul_cancel_right q p, fun _ h => (eq_mul_inv_iff_mul_eq).mpr h⟩
  isLocallySurjective := Presheaf.isLocallySurjective_of_surjective _ _ (fun _ y =>
    ⟨⟨y, (1 : G)⟩, rfl⟩)

structure Pull (G V : Type) [Group G] where
  apply : G → V → V
  one : ∀ v, apply 1 v = v
  mul : ∀ g h v, apply (g*h) v = apply h (apply g v)

variable (P : Pull G V)

def action (C : Type) [Category.{0} C] (P : Pull G V) :
    SheafActionQuotient.Action (group C G) (fiber C V) where
  act _ g v := P.apply (g : G)⁻¹ v
  one_act _ v := by change P.apply (1 : G)⁻¹ v = v; rw [inv_one, P.one]
  mul_act _ g h v := by
    change P.apply ((g : G)*h)⁻¹ v = P.apply (g : G)⁻¹ (P.apply (h : G)⁻¹ v)
    rw [mul_inv_rev, P.mul]
  natural _ _ _ := rfl

variable (w : C → V) (hw : ∀ {x y}, (f : x ⟶ y) → w x = P.apply (D.map f) (w y))

def descent (hw : ∀ {x y}, (f : x ⟶ y) → w x = P.apply (D.map f) (w y)) : SheafActionQuotient.Object (action C P) (base C) where
  torsor := torsor D
  value x p := P.apply (p : G)⁻¹ (w x.obj.unop)
  natural {x y} f p := by
    change G at p
    change P.apply p⁻¹ (w x.obj.unop) =
      P.apply (p * (D.map f.hom.unop : G))⁻¹ (w y.obj.unop)
    rw [hw f.hom.unop, mul_inv_rev, P.mul, ← P.mul (D.map f.hom.unop), mul_inv_cancel, P.one]
  equivariant x g p := by
    change G at g p
    change P.apply (g * p)⁻¹ (w x.obj.unop) = P.apply g⁻¹ (P.apply p⁻¹ (w x.obj.unop))
    rw [mul_inv_rev, P.mul]

def atChart (x : C) : (base C).obj.Elements := (base C).obj.elementsMk (Opposite.op x) ()

def sectionOf (hw : ∀ {x y}, (f : x ⟶ y) → w x = P.apply (D.map f) (w y)) :
    SplitSheaf.Tm (associated (torsor D) (action C P)) :=
  objectSection (descent D P w hw)

def read (s : SplitSheaf.Tm (associated (torsor D) (action C P))) (x : C) : V :=
  evaluate (torsor D) (action C P) (atChart x) (1 : G) (s.val (atChart x))

include hw in
theorem read_section (x : C) : read D P (sectionOf D P w hw) x = w x := by
  refine (objectSection_value (descent D P w hw) (atChart x) (1 : G)).trans ?_
  change P.apply (1 : G)⁻¹ (w x) = _
  rw [inv_one, P.one]

end SquareKit.FrameSections
