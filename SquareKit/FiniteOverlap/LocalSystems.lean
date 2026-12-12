import SquareKit.FiniteOverlap.ConstantMaps

/-! Evaluation of cones of equivalences at a terminal point. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section
namespace SquareKit.FiniteOverlap

namespace LocalSystem
open CategoryTheory Bicategory SquareKit HigherCategory ConstantCone ConstantMapping
open scoped Pseudofunctor.StrongTrans
variable (C : Type) [Category.{0} C] (B : Type) [Bicategory.{0,0} B]

structure Datum where
  diagram : Pseudofunctor (LocallyDiscrete C) B
  map_isEquivalenceArrow : ∀ {x y : LocallyDiscrete C} (f : x ⟶ y), IsEquivalenceArrow (diagram.map f)

abbrev Obj := InducedBicategory (Pseudofunctor (LocallyDiscrete C) B) (fun D : Datum C B => D.diagram)
variable {C B}

def constantDatum (b : B) : Datum C B where
  diagram := constant b
  map_isEquivalenceArrow _ := ⟨Bicategory.Equivalence.id b, rfl⟩

def inclusion : Pseudofunctor (Obj C B) (Pseudofunctor (LocallyDiscrete C) B) :=
  InducedBicategory.forget.toPseudofunctor

def evaluate (t : C) : Pseudofunctor (Obj C B) B :=
  inclusion.comp (ConstantMapping.evaluation t)

def constants : Pseudofunctor B (Obj C B) where
  obj := constantDatum
  map f := InducedBicategory.mkHom (constantTrans f)
  map₂ m := InducedBicategory.mkHom₂ (constantMod m)
  mapId b := InducedBicategory.isoMk (constantMapId b)
  mapComp f g := InducedBicategory.isoMk (constantMapComp f g)
  map₂_id := by intros; rfl
  map₂_comp := by intros; rfl
  map₂_whisker_left := by intros; apply InducedBicategory.hom₂_ext; exact constantFunctor.map₂_whisker_left _ _
  map₂_whisker_right := by intros; apply InducedBicategory.hom₂_ext; exact constantFunctor.map₂_whisker_right _ _
  map₂_associator := by intros; apply InducedBicategory.hom₂_ext; exact constantFunctor.map₂_associator _ _ _
  map₂_left_unitor := by intros; apply InducedBicategory.hom₂_ext; exact constantFunctor.map₂_left_unitor _
  map₂_right_unitor := by intros; apply InducedBicategory.hom₂_ext; exact constantFunctor.map₂_right_unitor _

def forgetHom (P Q : Obj C B) : (P ⟶ Q) ≌ (P.diagram ⟶ Q.diagram) where
  functor := {obj := fun f => f.hom, map := fun m => m.hom}
  inverse := {obj := InducedBicategory.mkHom, map := InducedBicategory.mkHom₂}
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _)
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _)

def liftEquivalence {P Q : Obj C B} (e : Bicategory.Equivalence P.diagram Q.diagram) :
    Bicategory.Equivalence P Q where
  hom := InducedBicategory.mkHom e.hom
  inv := InducedBicategory.mkHom e.inv
  unit := InducedBicategory.isoMk e.unit
  counit := InducedBicategory.isoMk e.counit
  left_triangle := by
    apply Iso.ext
    apply InducedBicategory.hom₂_ext
    exact e.left_triangle_hom

theorem constants_biequivalence (t : C) (ht : Limits.IsTerminal t) :
    IsBiequivalence (constants (C := C) (B := B)) := by
  constructor
  · intro P
    exact ⟨P.diagram.obj ⟨t⟩, ⟨liftEquivalence (Biequivalence.equivalenceSymm
      (NormalizedContraction.fromEquivalenceArrows t ht P.diagram P.map_isEquivalenceArrow))⟩⟩
  · intro b c
    let : (ConstantHom.constantHom (C := C) (b := b) (c := c)).IsEquivalence :=
      (ConstantHom.homEquivalence t ht).isEquivalence_inverse
    change (ConstantHom.constantHom ⋙ (forgetHom (constantDatum b) (constantDatum c)).inverse).IsEquivalence
    infer_instance

theorem constants_inclusion :
    (constants (C := C) (B := B)).comp inclusion = constantFunctor := by
  dsimp only [constants, inclusion, InducedBicategory.forget, StrictPseudofunctor.mk',
    constantFunctor, Pseudofunctor.comp]
  congr 1
  · funext b
    apply Iso.ext
    simp
  · funext b c d f g
    apply Iso.ext
    simp

theorem constants_evaluate (t : C) :
    (constants (B := B)).comp (evaluate t) = Pseudofunctor.id B := by
  unfold evaluate
  rw [← PseudofunctorComposition.comp_assoc, constants_inclusion,
    ConstantMapping.constant_evaluation]

theorem evaluation_biequivalence (t : C) (ht : Limits.IsTerminal t) :
    IsBiequivalence (evaluate (B := B) t) :=
  HomTransport.of_comp_left constants (evaluate t) (constants_biequivalence t ht)
    (by rw [constants_evaluate]; exact Biequivalence.id)

end LocalSystem

namespace StrictLocalSystem
open CategoryTheory Bicategory SquareKit HigherCategory StrictChainExtension
open scoped Pseudofunctor.StrongTrans
variable (I B : Type) [PartialOrder I] [Bicategory.{0,0} B]
structure Datum extends Data (I := I) (B := B) where
  edge_isEquivalenceArrow : ∀ {i j : I} (h : i < j), IsEquivalenceArrow (edge h)
variable {I B}

def Datum.system (D : Datum I B) : LocalSystem.Obj I B where
  diagram := D.toData.pseudofunctor
  map_isEquivalenceArrow {x y} f := by
    rcases x with ⟨x⟩
    rcases y with ⟨y⟩
    rcases f with ⟨f⟩
    change IsEquivalenceArrow (D.toData.map f)
    classical
    by_cases h : x = y
    · subst y
      have hf : f = 𝟙 x := Subsingleton.elim _ _
      subst f
      rw [D.toData.map_id]
      exact ⟨Bicategory.Equivalence.id _, rfl⟩
    · have hij := lt_of_le_of_ne (leOfHom f) h
      have hf : f = homOfLE hij.le := Subsingleton.elim _ _
      subst f
      rw [D.toData.map_strict hij]
      exact D.edge_isEquivalenceArrow hij

abbrev Obj (I B : Type) [PartialOrder I] [Bicategory.{0,0} B] :=
  InducedBicategory (LocalSystem.Obj I B) (fun D : Datum I B => D.system)

def inclusion : Pseudofunctor (Obj I B) (LocalSystem.Obj I B) :=
  InducedBicategory.forget.toPseudofunctor

def constant (b : B) : Datum I B where
  obj _ := b
  edge _ := 𝟙 b
  pair _ _ := (λ_ (𝟙 b)).symm
  assoc _ _ _ := by dsimp; bicategory
  edge_isEquivalenceArrow _ := ⟨Bicategory.Equivalence.id b, rfl⟩

def forgetHom (P Q : Obj I B) : (P ⟶ Q) ≌ (P.system ⟶ Q.system) where
  functor := {obj := fun f => f.hom, map := fun m => m.hom}
  inverse := {obj := InducedBicategory.mkHom, map := InducedBicategory.mkHom₂}
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _)
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _)

theorem inclusion_biequivalence (t : I) (ht : Limits.IsTerminal t) :
    IsBiequivalence (inclusion (I := I) (B := B)) := by
  constructor
  · intro P
    let Q : Obj I B := constant (P.diagram.obj ⟨t⟩)
    refine ⟨Q, ⟨?_⟩⟩
    have eQ := NormalizedContraction.fromEquivalenceArrows t ht Q.system.diagram Q.system.map_isEquivalenceArrow
    have eP := NormalizedContraction.fromEquivalenceArrows t ht P.diagram P.map_isEquivalenceArrow
    exact LocalSystem.liftEquivalence (Biequivalence.equivalenceComp eQ (Biequivalence.equivalenceSymm eP))
  · intro P Q
    exact (forgetHom P Q).isEquivalence_functor

end StrictLocalSystem

namespace ConstantConeEvaluation
open CategoryTheory Bicategory SquareKit IndexedDiagram IndexedCone HigherCategory
open ConstantConeRestriction
open scoped Pseudofunctor.StrongTrans
variable {I B : Type} [PartialOrder I] [Bicategory.{0,0} B]

def datum (P : Cone (ConstantIndexedCone.diagram (I := I) (B := B))) :
    StrictLocalSystem.Datum (OrderDual I) B where
  toData := restriction P
  edge_isEquivalenceArrow h := P.edge_isEquivalenceArrow h

theorem evaluation_biequivalence (t : OrderDual I) (ht : Limits.IsTerminal t) :
    IsBiequivalence (IndexedConeBicategory.evaluate (I := I) (F := ConstantIndexedCone.diagram (I := I) (B := B)) (show I from t)) := by
  constructor
  · intro b
    let D := StrictLocalSystem.constant (I := OrderDual I) b
    refine ⟨ConstantConeExtension.cone D.toData D.edge_isEquivalenceArrow, ⟨?_⟩⟩
    exact Bicategory.Equivalence.id b
  · intro P Q
    let A := ConstantConeHom.toHom P Q
    let D := StrictChainHom.extensionHom (D := restriction P) (E := restriction Q)
    let C := (LocalSystem.forgetHom (datum P).system (datum Q).system).inverse
    let E := (LocalSystem.evaluate t).toPrelaxFunctor.mapFunctor (datum P).system (datum Q).system
    let : A.IsEquivalence := ConstantConeHom.homEquivalence P Q
    let : D.IsEquivalence := StrictChainHom.extensionHom_isEquivalence
    let : C.IsEquivalence := (LocalSystem.forgetHom (datum P).system (datum Q).system).isEquivalence_inverse
    let : E.IsEquivalence := (LocalSystem.evaluation_biequivalence t ht).2 _ _
    change (A ⋙ D ⋙ C ⋙ E).IsEquivalence
    infer_instance

end ConstantConeEvaluation

end SquareKit.FiniteOverlap
