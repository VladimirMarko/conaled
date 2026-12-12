import SquareKit.Internal.GeometricMorphism

/-! Composition of the specified adjunctions, including the units. -/
set_option warningAsError true
set_option autoImplicit false
namespace SquareKit.Internal.GeometricMorphism
open CategoryTheory
universe u v w x a b c d
variable {A : Type u} {B : Type v} {C : Type w} {D : Type x}
    [Category.{a} A] [Category.{b} B] [Category.{c} C] [Category.{d} D]
    (f : GeometricMorphism A B) (g : GeometricMorphism B C) (h : GeometricMorphism C D)

theorem comp_id : f.comp (identity B) = f := by
  unfold comp identity
  congr 1
  ext X
  simp

theorem id_comp : (identity A).comp f = f := by
  unfold comp identity
  congr 1
  ext X
  simp

theorem comp_assoc : (f.comp g).comp h = f.comp (g.comp h) := by
  unfold comp
  congr 1
  ext X
  simp
end SquareKit.Internal.GeometricMorphism
