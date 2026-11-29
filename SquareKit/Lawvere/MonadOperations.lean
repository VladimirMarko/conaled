import SquareKit.Lawvere.Recovery
import Mathlib.CategoryTheory.Monad.Algebra
import Mathlib.CategoryTheory.Monad.Types

/-! Finite operations and their substitution, obtained from an actual monad on types. -/
namespace SquareKit.Lawvere
open CategoryTheory
universe u

namespace TypeMonad
variable (T : CategoryTheory.Monad (Type u))

def bind {X Y : Type u} (t : T.obj X) (f : X → T.obj Y) : T.obj Y :=
  T.μ.app Y (T.map (TypeCat.ofHom f) t)

@[simp] theorem bind_unit {X Y : Type u} (x : X) (f : X → T.obj Y) :
    bind T (T.η.app X x) f = f x := by
  have h : T.η.app X ≫ T.map (TypeCat.ofHom f) ≫ T.μ.app Y = TypeCat.ofHom f := by
    rw [← T.η.naturality_assoc]
    simp
  exact ConcreteCategory.congr_hom h x

@[simp] theorem bind_return {X : Type u} (t : T.obj X) :
    bind T t (T.η.app X) = t := by
  exact ConcreteCategory.congr_hom (T.right_unit X) t

theorem bind_assoc {X Y Z : Type u} (t : T.obj X)
    (f : X → T.obj Y) (g : Y → T.obj Z) :
    bind T (bind T t f) g = bind T t (fun x => bind T (f x) g) := by
  let a : Kleisli.mk T (ULift.{u} Unit) ⟶ Kleisli.mk T X :=
    ⟨TypeCat.ofHom (fun _ => t)⟩
  let b : Kleisli.mk T X ⟶ Kleisli.mk T Y := ⟨TypeCat.ofHom f⟩
  let c : Kleisli.mk T Y ⟶ Kleisli.mk T Z := ⟨TypeCat.ofHom g⟩
  exact congrArg (fun k => k.of (ULift.up ())) (Category.assoc a b c)

/-- The arities include zero; lifting keeps the monad's carrier universe fixed. -/
def operations : Operations.{u} where
  Op n := T.obj (ULift.{u} (Fin n))
  var i := T.η.app _ (ULift.up i)
  subst t σ := bind T t (fun i => σ i.down)
  var_subst i σ := bind_unit T (ULift.up i) (fun j => σ j.down)
  subst_var t := bind_return T t
  subst_assoc t σ τ := bind_assoc T t (fun i => σ i.down) (fun i => τ i.down)

variable {T} {U : CategoryTheory.Monad (Type u)}

theorem map_bind (h : T ⟶ U) {X Y : Type u} (t : T.obj X)
    (f : X → T.obj Y) :
    h.app Y (bind T t f) = bind U (h.app X t) (fun x => h.app Y (f x)) := by
  have e : T.map (TypeCat.ofHom f) ≫ T.μ.app Y ≫ h.app Y =
      h.app X ≫ U.map (TypeCat.ofHom f ≫ h.app Y) ≫ U.μ.app Y := by
    rw [h.app_μ]
    simp only [Category.assoc]
    rw [h.naturality_assoc, h.naturality_assoc, U.map_comp]
    simp only [Category.assoc]
  exact ConcreteCategory.congr_hom e t

def operationsMap (h : T ⟶ U) : (operations T).Map (operations U) where
  map t := h.app _ t
  map_var {n} i := by
    exact congrArg
      (fun k : ULift.{u} (Fin n) ⟶ U.obj (ULift.{u} (Fin n)) =>
        k (ULift.up i : ULift.{u} (Fin n))) (h.app_η (ULift.{u} (Fin n)))
  map_subst t σ := map_bind h t _

@[simp] theorem operationsMap_id {n} (t : (operations T).Op n) :
    (operationsMap (𝟙 T)).map t = t := rfl

@[simp] theorem operationsMap_comp {V : CategoryTheory.Monad (Type u)}
    (h : T ⟶ U) (k : U ⟶ V) {n} (t : (operations T).Op n) :
    (operationsMap (h ≫ k)).map t = (operationsMap k).map ((operationsMap h).map t) := rfl

theorem algebra_bind (A : T.Algebra) {X Y : Type u} (t : T.obj X)
    (f : X → T.obj Y) (x : Y → A.A) :
    A.a (T.map (TypeCat.ofHom x) (bind T t f)) =
      A.a (T.map (TypeCat.ofHom (fun i => A.a (T.map (TypeCat.ofHom x) (f i)))) t) := by
  have h : T.map (TypeCat.ofHom f) ≫ T.μ.app Y ≫ T.map (TypeCat.ofHom x) ≫ A.a =
      T.map (TypeCat.ofHom f ≫ T.map (TypeCat.ofHom x) ≫ A.a) ≫ A.a := by
    rw [← T.μ.naturality_assoc, A.assoc]
    simp only [Functor.map_comp, Functor.comp_map, Category.assoc]
  exact ConcreteCategory.congr_hom h t

def operationAlgebra (A : T.Algebra) : (operations T).Algebra where
  Carrier := A.A
  act t x := A.a (T.map (TypeCat.ofHom (fun i => x i.down)) t)
  var_act {n} i x := by
    have h : T.η.app (ULift.{u} (Fin n)) ≫
        T.map (TypeCat.ofHom (fun j => x j.down)) ≫ A.a =
        TypeCat.ofHom (fun j => x j.down) := by
      rw [← T.η.naturality_assoc, A.unit]
      simp
    exact congrArg (fun k : ULift.{u} (Fin n) ⟶ A.A => k (ULift.up i)) h
  subst_act t σ x := algebra_bind A t (fun i => σ i.down) (fun i => x i.down)

def operationAlgebraMap {A B : T.Algebra} (h : A ⟶ B) :
    operationAlgebra A ⟶ operationAlgebra B where
  toFun := h.f
  map_act {n} t x := by
    change Fin n → A.A at x
    have e : T.map (TypeCat.ofHom (fun i : ULift.{u} (Fin n) => x i.down)) ≫ A.a ≫ h.f =
        T.map (TypeCat.ofHom (fun i : ULift.{u} (Fin n) => h.f (x i.down))) ≫ B.a := by
      rw [← h.h, ← T.map_comp_assoc]
      rfl
    exact ConcreteCategory.congr_hom e t

def algebraFunctor : T.Algebra ⥤ (operations T).Algebra where
  obj := operationAlgebra
  map := operationAlgebraMap

instance : (algebraFunctor (T := T)).Faithful where
  map_injective h := by
    apply CategoryTheory.Monad.Algebra.Hom.ext
    apply ConcreteCategory.hom_ext
    exact congrFun (congrArg Operations.Algebra.Hom.toFun h)

end TypeMonad
end SquareKit.Lawvere
