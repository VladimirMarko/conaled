import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.Algebra.Category.MonCat.FilteredColimits
import Applications.Geometry.PointedMonoidAlgebra
import Mathlib.Algebra.Category.MonCat.Limits
import Mathlib.Algebra.GroupWithZero.Pi
import Mathlib.Algebra.GroupWithZero.Equiv

/-!
# Limits, colimits and native stalk prerequisites for pointed monoids

The category from contracted monoid algebra has limits and colimits indexed in
its carrier universe, with independent hom universe. Forgetting preserves limits
and filtered colimits, and reflects isomorphisms.
-/

open CategoryTheory Limits
universe u v
namespace PointedMonoidAlgebra.PointedCommMonCat
instance : ConcreteCategory PointedCommMonCat (· →*₀ ·) where
  hom f := f
  ofHom f := f

/-- A multiplicative equivalence preserves the absorbing zero as well. -/
def isoOfMulEquiv {X Y : PointedCommMonCat.{u}} (e : X ≃* Y) : X ≅ Y where
  hom := e.toMonoidWithZeroHom
  inv := e.symm.toMonoidWithZeroHom
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext x; exact e.apply_symm_apply x
instance forgetReflectsIsomorphisms : (forget PointedCommMonCat.{u}).ReflectsIsomorphisms where
  reflects {X Y} f _ := by
    let i := asIso ((forget PointedCommMonCat).map f)
    let e : X ≃* Y := { f.toMonoidHom, i.toEquiv with }
    exact (isoOfMulEquiv e).isIso_hom

variable {J : Type u} [Category.{v} J] (F : J ⥤ PointedCommMonCat.{u})
instance commMonoidWithZeroObj (j : J) : CommMonoidWithZero ((F ⋙ forget PointedCommMonCat).obj j) :=
  inferInstanceAs (CommMonoidWithZero (F.obj j))
/-- Compatible families in a diagram, closed under multiplication. -/
def sectionsSubmonoid : Submonoid (∀ j, F.obj j) where
  carrier := (F ⋙ forget PointedCommMonCat).sections
  one_mem' {j} {j'} f := by simp
  mul_mem' {a} {b} ah bh {j} {j'} f := by simp [← ah f, ← bh f]
instance sectionsCommMonoidWithZero :
    CommMonoidWithZero (F ⋙ forget PointedCommMonCat).sections where
  __ := (sectionsSubmonoid F).toCommMonoid
  zero := ⟨0, fun f => by simp⟩
  zero_mul x := Subtype.ext (funext fun j => zero_mul (x.val j))
  mul_zero x := Subtype.ext (funext fun j => mul_zero (x.val j))
/-- The cone of compatible families; consumers use the native limit API. -/
noncomputable def limitCone : Cone F where
  pt := .of (F ⋙ forget PointedCommMonCat).sections
  π := {
    app j := { toFun := fun x => x.val j
               map_zero' := rfl
               map_one' := rfl
               map_mul' := fun _ _ => rfl }
    naturality := fun i j f => by
      apply MonoidWithZeroHom.ext
      intro x
      exact (x.property f).symm }
/-- Evaluation of compatible families has the limit universal property. -/
noncomputable def limitConeIsLimit : IsLimit (limitCone F) := by
  refine IsLimit.ofFaithful (forget PointedCommMonCat) (Types.limitConeIsLimit _) ?_ ?_
  · intro s
    exact
      { toFun := fun x => ⟨fun j => s.π.app j x,
               fun f => congrArg (fun g => g x) (s.w f)⟩
        map_zero' := Subtype.ext (funext fun j => map_zero _)
        map_one' := Subtype.ext (funext fun j => map_one _)
        map_mul' := fun x y => Subtype.ext (funext fun j => map_mul _ x y) }
  · intro s
    rfl
instance hasLimit : HasLimit F := ⟨⟨limitCone F, limitConeIsLimit F⟩⟩
instance hasLimitsOfShape : HasLimitsOfShape J PointedCommMonCat.{u} where
  has_limit _ := inferInstance
instance hasLimitsOfSize : HasLimitsOfSize.{v, u} PointedCommMonCat.{u} where
  has_limits_of_shape _ _ := inferInstance
noncomputable instance forgetPreservesLimitsOfShape :
    PreservesLimitsOfShape J (forget PointedCommMonCat.{u}) where
  preservesLimit {F} := preservesLimit_of_preserves_limit_cone (limitConeIsLimit F)
    (Types.limitConeIsLimit (F ⋙ forget PointedCommMonCat))
noncomputable instance forgetPreservesLimitsOfSize :
    PreservesLimitsOfSize.{v, u} (forget PointedCommMonCat.{u}) where
  preservesLimitsOfShape := inferInstance
end PointedMonoidAlgebra.PointedCommMonCat

namespace PointedMonoidAlgebra.PointedCommMonCat.Colimits

variable {J : Type u} [Category.{v} J] (F : J ⥤ PointedCommMonCat.{u})

/-- Formal expressions in the diagram objects, before imposing the laws. -/
inductive Expr where
  | of (j : J) (x : F.obj j)
  | zero
  | one
  | mul (x y : Expr)

/-- The monoid laws and diagram equations generating the colimit relation. -/
inductive Rel : Expr F → Expr F → Prop where
  | refl (x) : Rel x x
  | symm {x y} : Rel x y → Rel y x
  | trans {x y z} : Rel x y → Rel y z → Rel x z
  | mul {x x' y y'} : Rel x x' → Rel y y' → Rel (.mul x y) (.mul x' y')
  | map {i j} (f : i ⟶ j) (x : F.obj i) : Rel (.of j (F.map f x)) (.of i x)
  | of_zero (j) : Rel (.of j 0) .zero
  | of_one (j) : Rel (.of j 1) .one
  | of_mul (j) (x y : F.obj j) : Rel (.of j (x * y)) (.mul (.of j x) (.of j y))
  | zero_mul (x) : Rel (.mul .zero x) .zero
  | one_mul (x) : Rel (.mul .one x) x
  | mul_comm (x y) : Rel (.mul x y) (.mul y x)
  | mul_assoc (x y z) : Rel (.mul (.mul x y) z) (.mul x (.mul y z))

instance setoid : Setoid (Expr F) where
  r := Rel F
  iseqv := ⟨Rel.refl, Rel.symm, Rel.trans⟩

/-- Formal expressions modulo the pointed commutative monoid and diagram laws. -/
def Carrier := Quotient (setoid F)

instance : CommMonoidWithZero (Carrier F) where
  zero := Quotient.mk _ .zero
  one := Quotient.mk _ .one
  mul := Quotient.map₂ Expr.mul (fun _ _ hx _ _ hy => Rel.mul hx hy)
  zero_mul := Quotient.ind fun x => Quotient.sound (Rel.zero_mul x)
  mul_zero := Quotient.ind fun x =>
    Quotient.sound (Rel.trans (Rel.mul_comm x .zero) (Rel.zero_mul x))
  one_mul := Quotient.ind fun x => Quotient.sound (Rel.one_mul x)
  mul_one := Quotient.ind fun x =>
    Quotient.sound (Rel.trans (Rel.mul_comm x .one) (Rel.one_mul x))
  mul_comm := Quotient.ind₂ fun x y => Quotient.sound (Rel.mul_comm x y)
  mul_assoc := Quotient.ind fun x => Quotient.ind₂ fun y z => Quotient.sound (Rel.mul_assoc x y z)

/-- Canonical maps from the objects of the diagram. -/
def inclusion (j : J) : F.obj j →*₀ Carrier F where
  toFun x := Quotient.mk _ (.of j x)
  map_zero' := Quotient.sound (Rel.of_zero j)
  map_one' := Quotient.sound (Rel.of_one j)
  map_mul' x y := Quotient.sound (Rel.of_mul j x y)

/-- The expression quotient receives the diagram. -/
def cocone : Cocone F where
  pt := .of (Carrier F)
  ι := {
    app := inclusion F
    naturality := fun i j f => by
      ext x
      exact Quotient.sound (Rel.map f x) }

/-- Evaluate formal expressions in a cocone. -/
def eval (s : Cocone F) : Expr F → s.pt
  | .of j x => s.ι.app j x
  | .zero => 0
  | .one => 1
  | .mul x y => eval s x * eval s y

theorem eval_rel (s : Cocone F) {x y : Expr F} (h : Rel F x y) :
    eval F s x = eval F s y := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | mul _ _ ih₁ ih₂ => exact congrArg₂ (· * ·) ih₁ ih₂
  | map f x => exact congrArg (fun g => g x) (s.w f)
  | of_zero => exact map_zero _
  | of_one => exact map_one _
  | of_mul => exact map_mul _ _ _
  | zero_mul => exact zero_mul _
  | one_mul => exact one_mul _
  | mul_comm => exact mul_comm _ _
  | mul_assoc => exact mul_assoc _ _ _

/-- Evaluation descends to the quotient. -/
def desc (s : Cocone F) : Carrier F →*₀ s.pt where
  toFun := Quotient.lift (eval F s) (fun _ _ => eval_rel F s)
  map_zero' := rfl
  map_one' := rfl
  map_mul' := Quotient.ind₂ fun _ _ => rfl

/-- The expression quotient is the categorical colimit. -/
def isColimit : IsColimit (cocone F) where
  desc := desc F
  fac s j := by ext x; rfl
  uniq s m h := by
    apply MonoidWithZeroHom.ext
    intro x
    induction x using Quotient.ind with
    | _ x =>
      induction x with
      | of j x => exact congrArg (fun g => g x) (h j)
      | zero => exact map_zero (show Carrier F →*₀ s.pt from m)
      | one => exact map_one (show Carrier F →*₀ s.pt from m)
      | mul x y hx hy => exact (map_mul (show Carrier F →*₀ s.pt from m) _ _).trans (congrArg₂ (· * ·) hx hy)

instance hasColimit : HasColimit F := ⟨⟨cocone F, isColimit F⟩⟩
instance hasColimitsOfShape : HasColimitsOfShape J PointedCommMonCat.{u} where
  has_colimit _ := inferInstance
instance hasColimitsOfSize : HasColimitsOfSize.{v, u} PointedCommMonCat.{u} where
  has_colimits_of_shape _ _ := inferInstance

end PointedMonoidAlgebra.PointedCommMonCat.Colimits

noncomputable section

namespace PointedMonoidAlgebra.PointedCommMonCat

/-- Forget the absorbing zero while retaining the commutative monoid. -/
def forgetToCommMon : PointedCommMonCat.{u} ⥤ CommMonCat.{u} where
  obj X := .of X
  map f := CommMonCat.ofHom f.toMonoidHom
instance : forgetToCommMon.Faithful where
  map_injective h := by
    apply MonoidWithZeroHom.ext
    intro x
    exact congrArg (fun f => f x) h
namespace Filtered
variable {J : Type u} [SmallCategory J] [IsFiltered J]
variable (F : J ⥤ PointedCommMonCat.{u})
abbrev underlying := F ⋙ forgetToCommMon
instance underlyingHasColimit : HasColimit (underlying F) :=
  ⟨⟨CommMonCat.FilteredColimits.colimitCocone _,
    CommMonCat.FilteredColimits.colimitCoconeIsColimit _⟩⟩
instance underlyingObj (j : J) : CommMonoidWithZero ((underlying F).obj j) :=
  inferInstanceAs (CommMonoidWithZero (F.obj j))
abbrev Carrier : CommMonCat.{u} := colimit (underlying F)
instance : Zero (Carrier F) := ⟨colimit.ι (underlying F) ((IsFiltered.nonempty (C := J)).some) 0⟩
theorem zero_eq (j : J) : (0 : Carrier F) = colimit.ι (underlying F) j 0 := by
  have h {i j : J} (f : i ⟶ j) :
      colimit.ι (underlying F) i 0 = colimit.ι (underlying F) j 0 := by
    have e := congrArg (fun g => g (0 : F.obj i)) (colimit.w (underlying F) f)
    change colimit.ι (underlying F) j (F.map f 0) = colimit.ι (underlying F) i 0 at e
    rw [map_zero] at e
    exact e.symm
  exact (h (IsFiltered.leftToMax ((IsFiltered.nonempty (C := J)).some) j)).trans
    (h (IsFiltered.rightToMax ((IsFiltered.nonempty (C := J)).some) j)).symm
instance : CommMonoidWithZero (Carrier F) where
  __ := (Carrier F).str
  zero_mul x := by
    obtain ⟨j, y, rfl⟩ := Concrete.colimit_exists_rep (underlying F) x
    rw [zero_eq F j, ← map_mul, zero_mul, ← zero_eq F j]
  mul_zero x := by
    obtain ⟨j, y, rfl⟩ := Concrete.colimit_exists_rep (underlying F) x
    rw [zero_eq F j, ← map_mul, mul_zero, ← zero_eq F j]
def cocone : Cocone F where
  pt := .of (Carrier F)
  ι := {
    app j := { (colimit.ι (underlying F) j).hom with map_zero' := (zero_eq F j).symm }
    naturality i j f := by
      apply MonoidWithZeroHom.ext
      intro x
      exact congrArg (fun f => f x) (colimit.w (underlying F) f) }
def isColimit : IsColimit (cocone F) := by
  refine IsColimit.ofFaithful forgetToCommMon (colimit.isColimit (underlying F)) ?_ ?_
  · intro s
    refine { (colimit.desc (underlying F) (forgetToCommMon.mapCocone s)).hom with
      map_zero' := ?_ }
    change (colimit.desc (underlying F) (forgetToCommMon.mapCocone s)).hom (0 : Carrier F) = (0 : s.pt)
    rw [zero_eq F ((IsFiltered.nonempty (C := J)).some)]
    exact (congrArg (fun f => f 0)
      (colimit.ι_desc (forgetToCommMon.mapCocone s) ((IsFiltered.nonempty (C := J)).some))).trans (map_zero (show F.obj (IsFiltered.nonempty (C := J)).some →*₀ s.pt from
        s.ι.app (IsFiltered.nonempty (C := J)).some))
  · intro s
    rfl
end Filtered
noncomputable instance forgetPreservesFilteredColimits :
    PreservesFilteredColimits (forget PointedCommMonCat.{u}) where
  preserves_filtered_colimits _J _ _ :=
    ⟨fun {F} => preservesColimit_of_preserves_colimit_cocone (Filtered.isColimit F)
      (isColimitOfPreserves (forget CommMonCat) (colimit.isColimit (Filtered.underlying F)))⟩
end PointedMonoidAlgebra.PointedCommMonCat
