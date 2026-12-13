import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.CategoryTheory.LiftingProperties.Adjunction

/-! Extension out of abelianized free groups along an inclusion of generators. -/
open CategoryTheory
namespace GeneratorExtension

universe u

theorem extend {A B X Y : Type u} {i : A ⟶ B} {p : X ⟶ Y}
    (hi : Function.Injective i) (hp : Function.Surjective p)
    {a : A ⟶ X} {b : B ⟶ Y} (s : CommSq a i p b) : Nonempty s.LiftStruct := by
  classical
  let t : B → X := fun y =>
    if h : ∃ x, i x = y then a h.choose else (hp (b y)).choose
  refine ⟨⟨TypeCat.ofHom t, ?_, ?_⟩⟩
  · ext x
    change t (i x) = a x
    have h : ∃ z, i z = i x := ⟨x,rfl⟩
    exact (dite_eq_left h).trans (congrArg a (hi h.choose_spec))
  · ext y
    change p (t y) = b y
    unfold t
    split
    next h =>
      have e : p (a h.choose) = b (i h.choose) := ConcreteCategory.congr_hom s.w h.choose
      exact e.trans (congrArg b h.choose_spec)
    next => exact (hp (b y)).choose_spec

theorem abelian {A B : Type u} {X Y : CommGrpCat.{u}} {i : A ⟶ B} {p : X ⟶ Y}
    (hi : Function.Injective i) (hp : Function.Surjective p)
    {a : GrpCat.abelianize.obj (GrpCat.free.obj A) ⟶ X}
    {b : GrpCat.abelianize.obj (GrpCat.free.obj B) ⟶ Y}
    (s : CommSq a (GrpCat.abelianize.map (GrpCat.free.map i)) p b) : Nonempty s.LiftStruct :=
  Nonempty.map (s.rightAdjointLiftStructEquiv GrpCat.abelianizeAdj).symm (Nonempty.map ((s.right_adjoint GrpCat.abelianizeAdj).rightAdjointLiftStructEquiv GrpCat.adj).symm (extend hi hp ((s.right_adjoint GrpCat.abelianizeAdj).right_adjoint GrpCat.adj)))
end GeneratorExtension
