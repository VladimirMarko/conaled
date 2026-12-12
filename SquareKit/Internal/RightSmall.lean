import SquareKit.Internal.RepresentableClassification
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.Logic.Small.Basic

/-! Test a right adjoint on small images of representables to bound
its fibers, independently of the size of the base presheaf. -/
set_option warningAsError true
set_option autoImplicit false
namespace SquareKit.RepresentableClassification
open CategoryTheory
universe u v w
variable {C D : Type} [SmallCategory C] [SmallCategory D]
    {L : Context.{u} C ⥤ Context.{w} D} {R : Context.{w} D ⥤ Context.{u} C}
    (a : L ⊣ R) {X Y : Context.{w} D} {p : X ⟶ Y}

include a in
theorem right_small (hp : ∀ J (y : Y.obj J), Small.{v} {x // p.app J x = y})
    (I : Cᵒᵖ) (h : ∀ J, Small.{v} ((L.obj (representable I.unop)).obj J))
    (y : (R.obj Y).obj I) : Small.{v} {x // (R.map p).app I x = y} := by
  let F := L.obj (representable I.unop)
  let t := (a.homEquiv _ _).symm (represented ((R.obj Y).elementsMk I y))
  let T := {x // (R.map p).app I x = y}
  let m (x : T) := (a.homEquiv _ _).symm (represented ((R.obj X).elementsMk I x.val))
  have e (x : T) : m x ≫ p = t := by
    apply (a.homEquiv _ _).injective
    rw [a.homEquiv_naturality_right]
    unfold m t
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← represented_naturality]
    let g (z : (R.obj Y).obj I) : representable I.unop ⟶ R.obj Y := represented ((R.obj Y).elementsMk I z)
    exact congrArg g x.property
  let encode : T → ∀ J (b : F.obj J), {x // p.app J x = t.app J b} :=
    fun x J b => ⟨(m x).app J b, ConcreteCategory.congr_hom (NatTrans.congr_app (e x) J) b⟩
  apply small_of_injective (f := encode)
  intro x z u
  have l : m x = m z := by
    apply NatTrans.ext
    funext J
    apply ConcreteCategory.hom_ext
    exact fun b => congrArg Subtype.val (congrFun (congrFun u J) b)
  have k := (a.homEquiv _ _).symm.injective l
  apply Subtype.ext
  exact (represented_id _).symm.trans ((ConcreteCategory.congr_hom (NatTrans.congr_app k I)
    ⟨𝟙 I.unop⟩).trans (represented_id _))
end SquareKit.RepresentableClassification
