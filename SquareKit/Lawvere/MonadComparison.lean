import SquareKit.Lawvere.FreeMonad
import SquareKit.Lawvere.Restriction

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! The algebra comparison for the free equational term monad. -/
namespace SquareKit.Lawvere.Presentation
noncomputable section
open CategoryTheory
universe u v w
variable {P : Presentation.{u}}

theorem Free.eval_hom {A B : P.EquationModel.{u,w}} (h : A ⟶ B)
    {X : Type v} (x : X → A.Carrier) (q : P.Free X) :
    h.toFun (Free.eval A x q) = Free.eval B (fun i => h.toFun (x i)) q := by
  induction q using Quotient.inductionOn with
  | _ t =>
    change h.toFun (FinitaryTerm.fold A.operation x t) = _
    induction t with
    | leaf => rfl
    | node op ts ih =>
      change h.toFun (A.operation op _) = B.operation op _
      rw [h.operation]
      exact congrArg (B.operation op) (funext ih)

def EquationModel.monadAlgebra (A : P.EquationModel.{u,u}) : P.monad.Algebra where
  A := A.Carrier
  a := TypeCat.ofHom (Free.eval A id)
  unit := by ext x; rfl
  assoc := by
    ext q
    change P.Free (P.Free A.Carrier) at q
    change Free.eval A id (Free.bind q id) =
      Free.eval A id (Free.bind q (fun t => Free.pure (Free.eval A id t)))
    rw [Free.eval_bind, Free.eval_bind]
    rfl

def EquationModel.monadAlgebraMap {A B : P.EquationModel.{u,u}} (h : A ⟶ B) :
    A.monadAlgebra ⟶ B.monadAlgebra where
  f := TypeCat.ofHom h.toFun
  h := by
    ext q
    change P.Free A.Carrier at q
    change Free.eval B id (Free.bind q (fun x => Free.pure (h.toFun x))) =
      h.toFun (Free.eval A id q)
    rw [Free.eval_bind]
    exact (Free.eval_hom h id q).symm

def EquationModel.monadFunctor : P.EquationModel.{u,u} ⥤ P.monad.Algebra where
  obj := EquationModel.monadAlgebra
  map := EquationModel.monadAlgebraMap

theorem EquationModel.monadAlgebra_node (A : P.EquationModel.{u,u})
    (op : P.Symbol) (x : Fin (P.arity op) → A.Carrier) :
    A.monadAlgebra.a (Free.node op (fun i => Free.pure (x i))) = A.operation op x := by
  exact Free.eval_node A id op _

def EquationModel.homOfMonadHom {A B : P.EquationModel.{u,u}}
    (h : A.monadAlgebra ⟶ B.monadAlgebra) : A ⟶ B where
  toFun := h.f
  operation op x := by
    have e := congrArg (fun k : P.Free A.Carrier ⟶ B.Carrier =>
      k (Free.node op (fun i => Free.pure (x i)))) h.h
    change Free.eval B id
      (Free.bind (Free.node op (fun i => Free.pure (x i))) (fun a => Free.pure (h.f a))) =
      h.f (Free.eval A id (Free.node op (fun i => Free.pure (x i)))) at e
    rw [Free.bind_node] at e
    simp only [Free.pure_bind, Free.eval_node, Free.eval_pure, id_eq] at e
    exact e.symm

def EquationModel.monadFullyFaithful : (EquationModel.monadFunctor (P := P)).FullyFaithful where
  preimage := EquationModel.homOfMonadHom
  map_preimage _ := by ext; rfl
  preimage_map _ := by apply EquationModel.Hom.ext; rfl

def nativeOperation (A : P.monad.Algebra) (op : P.Symbol)
    (x : Fin (P.arity op) → A.A) : A.A :=
  A.a (Free.node op (fun i => Free.pure (x i)))

theorem native_node (A : P.monad.Algebra) (op : P.Symbol)
    (q : Fin (P.arity op) → P.Free A.A) :
    A.a (Free.node op q) = nativeOperation A op (fun i => A.a (q i)) := by
  have h := congrArg (fun k : P.Free (P.Free A.A) ⟶ A.A =>
    k (Free.node op (fun i => Free.pure (q i)))) A.assoc
  change A.a (Free.bind (Free.node op (fun i => Free.pure (q i))) id) =
    A.a (Free.bind (Free.node op (fun i => Free.pure (q i))) (fun t => Free.pure (A.a t))) at h
  simpa only [Free.bind_node, Free.pure_bind, id_eq, nativeOperation] using h

theorem native_fold (A : P.monad.Algebra) {X : Type v} (x : X → A.A)
    (t : P.FreeTerm X) :
    FinitaryTerm.fold (nativeOperation A) x t =
      A.a (Free.mk (t.bind (fun i => .leaf (x i)))) := by
  induction t with
  | leaf i =>
    exact (congrArg (fun k : A.A ⟶ A.A => k (x i)) A.unit).symm
  | node op ts ih =>
    change nativeOperation A op _ = A.a (Free.mk (.node op _))
    rw [← Free.node_mk, native_node]
    exact congrArg (nativeOperation A op) (funext ih)

def nativeEquationModel (A : P.monad.Algebra) : P.EquationModel.{u,u} where
  Carrier := A.A
  operation := nativeOperation A
  laws e x := by
    rw [native_fold, native_fold]
    apply congrArg A.a
    exact Quotient.sound (FreeEqual.equation e (fun i => .leaf (x i)))

theorem native_eval (A : P.monad.Algebra) (q : P.Free A.A) :
    Free.eval (nativeEquationModel A) id q = A.a q := by
  induction q using Quotient.inductionOn with
  | _ t =>
    change FinitaryTerm.fold (nativeOperation A) id t = A.a (Free.mk t)
    rw [native_fold]
    simp only [id_eq, FinitaryTerm.bind_leaf]

def nativeAlgebraIso (A : P.monad.Algebra) : (nativeEquationModel A).monadAlgebra ≅ A :=
  CategoryTheory.Monad.Algebra.isoMk (Iso.refl _) (by
    ext q
    change P.Free A.A at q
    change A.a (Free.bind q Free.pure) = Free.eval (nativeEquationModel A) id q
    rw [Free.bind_pure, native_eval])

instance : (EquationModel.monadFunctor (P := P)).Full :=
  EquationModel.monadFullyFaithful.full

instance : (EquationModel.monadFunctor (P := P)).Faithful :=
  EquationModel.monadFullyFaithful.faithful

instance : (EquationModel.monadFunctor (P := P)).EssSurj where
  mem_essImage A := ⟨nativeEquationModel A, ⟨nativeAlgebraIso A⟩⟩

instance : (EquationModel.monadFunctor (P := P)).IsEquivalence where

/-- All algebras of the constructed monad are exactly models of the equations. -/
noncomputable def equationMonadEquivalence : P.EquationModel.{u,u} ≌ P.monad.Algebra :=
  EquationModel.monadFunctor.asEquivalence

end
end SquareKit.Lawvere.Presentation

namespace SquareKit.Lawvere.Operations.Map
noncomputable section
open CategoryTheory TypeMonad
universe u
variable {O : Operations.{u}} {T : CategoryTheory.Monad (Type u)} (φ : O.Map (operations T))

def nativeFreeModel (X : Type u) : O.canonicalPresentation.EquationModel where
  Carrier := T.obj X
  operation s x := bind T (φ.map s.2) (fun i => x i.down)
  laws e x := by
    cases e with
    | inl e =>
      change bind T (φ.map (O.var e.2)) (fun i => x i.down) = x e.2
      rw [φ.map_var]
      exact bind_unit T (ULift.up e.2) _
    | inr e =>
      change bind T (φ.map (O.subst e.2.2.1 e.2.2.2)) (fun i => x i.down) =
        bind T (φ.map e.2.2.1) (fun i => bind T (φ.map (e.2.2.2 i.down)) (fun j => x j.down))
      rw [φ.map_subst]
      exact bind_assoc T (φ.map e.2.2.1) _ _

def nativeBindHom {X Y : Type u} (f : X → T.obj Y) :
    φ.nativeFreeModel X ⟶ φ.nativeFreeModel Y where
  toFun t := bind T t f
  operation s x := bind_assoc T (φ.map s.2) (fun i => x i.down) f

def evaluate {X : Type u} (q : O.canonicalPresentation.Free X) : T.obj X :=
  Presentation.Free.eval (φ.nativeFreeModel X) (T.η.app X) q

@[simp] theorem evaluate_pure {X : Type u} (x : X) :
    φ.evaluate (Presentation.Free.pure x) = T.η.app X x := rfl

theorem evaluate_bind {X Y : Type u} (q : O.canonicalPresentation.Free X)
    (f : X → O.canonicalPresentation.Free Y) :
    φ.evaluate (Presentation.Free.bind q f) = bind T (φ.evaluate q) (fun x => φ.evaluate (f x)) := by
  rw [evaluate, Presentation.Free.eval_bind]
  have h := Presentation.Free.eval_hom (φ.nativeBindHom (fun x => φ.evaluate (f x)))
    (T.η.app X) q
  change bind T (φ.evaluate q) _ = Presentation.Free.eval (φ.nativeFreeModel Y)
    (fun x => bind T (T.η.app X x) (fun i => φ.evaluate (f i))) q at h
  rw [h]
  congr 1
  funext x
  exact (bind_unit T x (fun i => φ.evaluate (f i))).symm

theorem evaluate_rename {X Y : Type u} (f : X → Y) (q : O.canonicalPresentation.Free X) :
    φ.evaluate (Presentation.Free.bind q (fun x => Presentation.Free.pure (f x))) =
      T.map (TypeCat.ofHom f) (φ.evaluate q) := by
  rw [φ.evaluate_bind]
  change bind T (φ.evaluate q) (fun x => T.η.app Y (f x)) = _
  change (T.map (TypeCat.ofHom f ≫ T.η.app Y) ≫ T.μ.app Y) _ = _
  simp only [T.map_comp, Category.assoc, T.right_unit]
  rfl

/-- A clone map into native finite operations extends to a monad morphism. -/
def toMonadHom : O.freeMonad ⟶ T where
  app X := TypeCat.ofHom φ.evaluate
  naturality {X Y} f := by
    apply ConcreteCategory.hom_ext
    intro q
    exact φ.evaluate_rename f q
  app_η X := by apply ConcreteCategory.hom_ext; intro x; rfl
  app_μ X := by
    apply ConcreteCategory.hom_ext
    intro q
    change φ.evaluate (Presentation.Free.bind q (fun t => t)) =
      T.μ.app X (φ.evaluate (Presentation.Free.bind q
        (fun t => Presentation.Free.pure (φ.evaluate t))))
    rw [φ.evaluate_rename]
    exact φ.evaluate_bind q (fun t => t)

theorem evaluate_inverse {n} (t : O.Op n) :
    φ.evaluate ((O.freeMonadOperationsEquiv n).symm t) = φ.map t := by
  change φ.evaluate (Presentation.Free.rename ULift.up
    (Presentation.Free.mk (.node ⟨n,t⟩ FinitaryTerm.leaf))) = _
  rw [← Presentation.Free.node_mk]
  change φ.evaluate (Presentation.Free.bind
    (Presentation.Free.node ⟨n,t⟩ (fun i => Presentation.Free.pure i))
    (fun i => Presentation.Free.pure (ULift.up i))) = _
  rw [Presentation.Free.bind_node]
  simp only [Presentation.Free.pure_bind]
  change Presentation.Free.eval (φ.nativeFreeModel (ULift.{u} (Fin n))) _ _ = _
  rw [Presentation.Free.eval_node]
  exact bind_return T (φ.map t)

end
end SquareKit.Lawvere.Operations.Map


namespace SquareKit.Lawvere.Operations.Map
universe u
variable {O : Operations.{u}} {T : CategoryTheory.Monad (Type u)} (φ : O.Map (TypeMonad.operations T))

theorem evaluate_finite {n} (q : O.canonicalPresentation.Free (ULift.{u} (Fin n))) :
    φ.evaluate q = φ.map (O.freeMonadOperationsEquiv n q) := by
  obtain ⟨t, rfl⟩ := (O.freeMonadOperationsEquiv n).symm.surjective q
  rw [φ.evaluate_inverse, Equiv.apply_symm_apply]

end SquareKit.Lawvere.Operations.Map


namespace SquareKit.Lawvere.TypeMonad
noncomputable section
open CategoryTheory
universe u
variable (T : CategoryTheory.Monad (Type u))

/-- Evaluation is the extension of the identity map of native finite operations. -/
def evaluate {X : Type u} : (operations T).canonicalPresentation.Free X → T.obj X :=
  (Operations.Map.id (operations T)).evaluate (T := T)

def evaluation : (operations T).freeMonad ⟶ T :=
  (Operations.Map.id (operations T)).toMonadHom (T := T)

@[simp] theorem evaluate_pure {X : Type u} (x : X) :
    evaluate T (Presentation.Free.pure x) = T.η.app X x := rfl

theorem evaluate_bind {X Y : Type u} (q : (operations T).canonicalPresentation.Free X)
    (f : X → (operations T).canonicalPresentation.Free Y) :
    evaluate T (Presentation.Free.bind q f) = bind T (evaluate T q) (fun x => evaluate T (f x)) :=
  (Operations.Map.id (operations T)).evaluate_bind (T := T) q f

theorem evaluate_inverse {n} (t : (operations T).Op n) :
    evaluate T ((operations T).freeMonadOperationsEquiv n |>.symm t) = t :=
  (Operations.Map.id (operations T)).evaluate_inverse (T := T) t

theorem evaluate_finite {n} (q : (operations T).canonicalPresentation.Free (ULift.{u} (Fin n))) :
    evaluate T q = (operations T).freeMonadOperationsEquiv n q :=
  (Operations.Map.id (operations T)).evaluate_finite (T := T) q

end
end SquareKit.Lawvere.TypeMonad

namespace SquareKit.Lawvere.Operations
noncomputable section
open CategoryTheory
universe u w
variable (O : Operations.{u})

/-- Canonical presentation recovery keeps the carrier and every homomorphism. -/
def canonicalAlgebraEquivalence : O.Algebra.{u,w} ≌ O.canonicalPresentation.operations.Algebra.{u,w} :=
  CategoryTheory.Equivalence.mk (Algebra.restrict O.decode) (Algebra.restrict O.encode)
    (NatIso.ofComponents (fun A =>
      { hom := ⟨id, fun t x => by change A.act t x = A.act (O.decode.map (O.encode.map t)) x; rw [decode_encode]⟩
        inv := ⟨id, fun t x => by change A.act (O.decode.map (O.encode.map t)) x = A.act t x; rw [decode_encode]⟩
        hom_inv_id := rfl
        inv_hom_id := rfl }) (by intro A B f; rfl))
    (NatIso.ofComponents (fun A =>
      { hom := ⟨id, fun t x => by
          change A.act (O.encode.map (O.decode.map t)) x = A.act t x
          exact congrArg (fun F : O.canonicalPresentation.operations.Map _ => A.act (F.map t) x) O.encode_decode⟩
        inv := ⟨id, fun t x => by
          change A.act t x = A.act (O.encode.map (O.decode.map t)) x
          exact (congrArg (fun F : O.canonicalPresentation.operations.Map _ => A.act (F.map t) x) O.encode_decode).symm⟩
        hom_inv_id := rfl
        inv_hom_id := rfl }) (by intro A B f; rfl))

/-- The clone-algebra comparison uses the existing equation and model recovery. -/
def algebraMonadEquivalence : O.Algebra.{u,u} ≌ O.freeMonad.Algebra :=
  (O.canonicalAlgebraEquivalence.trans O.canonicalPresentation.equationAlgebraEquivalence.symm).trans
    O.canonicalPresentation.equationMonadEquivalence

def modelMonadEquivalence : Model O.theory (Type u) ≌ O.freeMonad.Algebra :=
  Algebra.modelEquivalence.symm.trans O.algebraMonadEquivalence

end
end SquareKit.Lawvere.Operations

namespace SquareKit.Lawvere.Theory
noncomputable section
universe u v
variable (T : Theory.{u,v})

/-- Nonskeletal models retain the existing original-generator recovery. -/
def modelMonadEquivalence : Model T (Type v) ≌ T.operations.freeMonad.Algebra :=
  T.algebraModelEquivalence.symm.trans T.operations.algebraMonadEquivalence

end
end SquareKit.Lawvere.Theory

namespace SquareKit.Lawvere.TypeMonad
noncomputable section
open CategoryTheory
universe u
variable {T U : CategoryTheory.Monad (Type u)}

/-- Native algebra restriction commutes with finite-operation restriction on the same carrier. -/
def algebraRestrictionIso (h : T ⟶ U) :
    algebraFunctor (T := U) ⋙ Operations.Algebra.restrict (operationsMap h) ≅
      Monad.algebraFunctorOfMonadHom h ⋙ algebraFunctor (T := T) :=
  NatIso.ofComponents (fun A =>
    { hom := ⟨id, fun {n} t x => by
        change A.a (U.map (TypeCat.ofHom (fun i : ULift.{u} (Fin n) => x i.down))
          (h.app _ t)) = A.a (h.app _ (T.map (TypeCat.ofHom (fun i => x i.down)) t))
        exact congrArg A.a (ConcreteCategory.congr_hom (h.naturality
          (TypeCat.ofHom (fun i : ULift.{u} (Fin n) => x i.down))) t).symm⟩
      inv := ⟨id, fun {n} t x => by
        change A.a (h.app _ (T.map (TypeCat.ofHom (fun i : ULift.{u} (Fin n) => x i.down)) t)) =
          A.a (U.map (TypeCat.ofHom (fun i => x i.down)) (h.app _ t))
        exact congrArg A.a (ConcreteCategory.congr_hom (h.naturality
          (TypeCat.ofHom (fun i : ULift.{u} (Fin n) => x i.down))) t)⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }) (by intro A B f; rfl)

end
end SquareKit.Lawvere.TypeMonad

namespace SquareKit.Lawvere.TypeMonad
open CategoryTheory
universe u
variable {T U : CategoryTheory.Monad (Type u)}

@[simp] theorem algebraRestrictionIso_apply (h : T ⟶ U) (A : U.Algebra) (x : A.A) :
    ((algebraRestrictionIso h).hom.app A).toFun x = x := rfl

end SquareKit.Lawvere.TypeMonad
