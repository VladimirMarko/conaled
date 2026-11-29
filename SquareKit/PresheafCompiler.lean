import SquareKit.AmbientCompiler
import SquareKit.ClosedMap
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

/-! Ordinary presheaf functions retain their action at every future stage and
its naturality. Products use the compiler's environment-first convention. -/
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SquareKit.PresheafCompiler
open CategoryTheory MonoidalCategory Opposite
universe u
variable (C : Type u) [Category.{u} C]
abbrev Ambient := Cᵒᵖ ⥤ Type u
abbrev ops : CategoryOps (Ambient C) := ofCategory _

variable {C}

def terminal : TerminalOps (ops C) where
  unit := (Functor.const _).obj PUnit
  terminal := { app _ := ↾fun _ => PUnit.unit }

def products : ProductOps (ops C) where
  prod A B := A ⊗ B
  fst := { app _ := ↾Prod.fst }
  snd := { app _ := ↾Prod.snd }
  pair f g := {
    app U := ↾fun x => (f.app U x, g.app U x)
    naturality U V h := by
      ext x
      have hf := f.naturality_apply h x
      have hg := g.naturality_apply h x
      exact congrArg₂ Prod.mk hf hg }

def closed : ClosedOps (ops C) products where
  exp A B := A.functorHom B
  evaluation {A B} := {
    app U := ↾fun x => x.1.app U (𝟙 U) x.2
    naturality U V h := by
      ext ⟨f, a⟩
      change (f.app V (h ≫ 𝟙 V)) (A.map h a) = B.map h (f.app U (𝟙 U) a)
      simpa using ConcreteCategory.congr_hom (f.naturality h (𝟙 U)) a }
  curry {X A B} f := (Functor.functorHomEquiv A B X).symm {
    app U x := ↾fun a => f.app U (x, a)
    naturality {U V} h x := by
      ext a
      exact congrArg (fun (k : (X ⊗ A).obj U ⟶ B.obj V) => k (x, a)) (f.naturality h) }

theorem product_laws : ProductLaws (equality (ops C)) products where
  fst_pair f g := by dsimp [equality, ops, ofCategory]; ext U x; rfl
  snd_pair f g := by dsimp [equality, ops, ofCategory]; ext U x; rfl
  pair_eta f := by dsimp [equality, ops, ofCategory]; ext U x; rfl

theorem terminal_laws : TerminalLaws (equality (ops C)) terminal where
  unique f := by dsimp [equality, ops, ofCategory]; ext U x; change (_ : PUnit) = _; exact Subsingleton.elim _ _

theorem closed_beta {X A B : Ambient C} (f : X ⊗ A ⟶ B) :
    closed.uncurry (closed.curry f) = f := by
  dsimp [equality, ops, ofCategory]
  ext U x
  change f.app U (X.map (𝟙 U) x.1, x.2) = f.app U x
  simp

theorem closed_eta {X A B : Ambient C} (f : X ⟶ A.functorHom B) :
    closed.curry (closed.uncurry f) = f := by
  dsimp [equality, ops, ofCategory]
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro x
  apply Functor.functorHom_ext
  intro V h
  apply ConcreteCategory.hom_ext
  intro a
  change (f.app V (X.map h x)).app V (𝟙 V) a = (f.app U x).app V h a
  have e := congrArg (fun k => k.app V (𝟙 V) a) (f.naturality_apply h x)
  simpa [Functor.functorHom, Functor.homObjFunctor] using e

theorem closed_laws : ClosedLaws (equality (ops C)) products closed :=
  ClosedLaws.of_beta_eta (equality_congr _) (ofCategory_laws _)
    ⟨by intros; subst_vars; rfl⟩ product_laws ⟨by intros; subst_vars; rfl⟩ closed_beta closed_eta

/-- Decoding is evaluation at the identity generalized point. -/
def decode {A B : C} (f : yoneda.obj A ⟶ yoneda.obj B) : A ⟶ B :=
  f.app (op A) (𝟙 A)

theorem decode_stage {A B U : C} (f : yoneda.obj A ⟶ yoneda.obj B) (g : U ⟶ A) :
    f.app (op U) g = g ≫ decode f := by
  simpa [decode] using (f.naturality_apply g.op (𝟙 A))

 @[simp] theorem decode_map {A B : C} (f : A ⟶ B) : decode (yoneda.map f) = f := by
  simp [decode]

 @[simp] theorem map_decode {A B : C} (f : yoneda.obj A ⟶ yoneda.obj B) :
    yoneda.map (decode f) = f := by
  ext U g
  exact (decode_stage f g).symm

theorem decode_unique {A B : C} (f : yoneda.obj A ⟶ yoneda.obj B) (g : A ⟶ B) :
    yoneda.map g = f ↔ g = decode f := by
  constructor
  · intro h; rw [← h, decode_map]
  · rintro rfl; exact map_decode f

theorem map_reflects {A B : C} (f g : A ⟶ B) : yoneda.map f = yoneda.map g ↔ f = g := by
  constructor
  · intro h; simpa using congrArg decode h
  · rintro rfl; rfl

theorem decode_comp {A B D : C} (f : yoneda.obj A ⟶ yoneda.obj B)
    (g : yoneda.obj B ⟶ yoneda.obj D) : decode (f ≫ g) = decode f ≫ decode g := by
  exact decode_stage g (decode f)

/-- Unit-domain functions are represented by their value. -/
def unitExponentialIso (A : Ambient C) : A ≅ terminal.unit.functorHom A where
  hom := closed.curry (products.fst (a := A) (b := terminal.unit))
  inv := {
    app U := ↾fun f => f.app U (𝟙 U) PUnit.unit
    naturality U V h := by
      ext f
      change f.app V (h ≫ 𝟙 V) PUnit.unit = A.map h (f.app U (𝟙 U) PUnit.unit)
      simpa [terminal] using ConcreteCategory.congr_hom (f.naturality h (𝟙 U)) PUnit.unit }
  hom_inv_id := by
    ext U x
    change A.map (𝟙 U) x = x
    simp
  inv_hom_id := by
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro f
    apply Functor.functorHom_ext
    intro V h
    apply ConcreteCategory.hom_ext
    intro x
    change A.map h (f.app U (𝟙 U) PUnit.unit) = f.app V h x
    cases x
    simpa [terminal] using (ConcreteCategory.congr_hom (f.naturality h (𝟙 U)) PUnit.unit).symm

theorem unitExponential_evaluation (A : Ambient C) (U : Cᵒᵖ)
    (f : (terminal.unit.functorHom A).obj U) :
    (unitExponentialIso A).inv.app U f = closed.evaluation.app U (f, PUnit.unit) := rfl

theorem unitExponential_curry {X A : Ambient C} (f : X ⊗ terminal.unit ⟶ A)
    (U : Cᵒᵖ) (x : X.obj U) :
    (closed.curry f ≫ (unitExponentialIso A).inv).app U x = f.app U (x, PUnit.unit) := by
  change f.app U (X.map (𝟙 U) x, PUnit.unit) = _
  simp

end SquareKit.PresheafCompiler
