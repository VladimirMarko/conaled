import SquareKit.FiniteOverlap.Cones
import SquareKit.FiniteOverlap.ProductMaps

/-! Restricting objects and expressing the associator as a natural comparison. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section
namespace SquareKit.FiniteOverlap

namespace TripleNaturality
open CategoryTheory Bicategory SquareKit
open PseudofunctorMapping PseudofunctorPostcomposition PseudofunctorComposition
open scoped Pseudofunctor.StrongTrans
variable {A B C D : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B]
  [Bicategory.{0,0} C] [Bicategory.{0,0} D]
variable (r01 : Pseudofunctor B A) (r12 : Pseudofunctor C B)
  (r23 : Pseudofunctor D C) (r02 : Pseudofunctor C A)
  (r13 : Pseudofunctor D B) (r03 : Pseudofunctor D A)
  (c012 : r12.comp r01 ⟶ r02) (c123 : r23.comp r12 ⟶ r13)
  (c023 : r23.comp r02 ⟶ r03) (c013 : r13.comp r01 ⟶ r03)

def normalizedLeft := ConstantIndexedCone.rebase (preTrans r23 c012 ≫ c023)
  (comp_assoc r23 r12 r01).symm rfl rfl rfl

def normalized (a : TripleComponent.left r01 r12 r23 r02 r03 c012 c023 ≅
    TripleComponent.right r01 r12 r23 r13 r03 c123 c013) :
    normalizedLeft r01 r12 r23 r02 r03 c012 c023 ≅
      TripleComponent.right r01 r12 r23 r13 r03 c123 c013 :=
  (ConstantIndexedCone.prependEqIso (comp_assoc r23 r12 r01) rfl
    (preTrans r23 c012 ≫ c023)).symm ≪≫ a

theorem component_eq (a : TripleComponent.left r01 r12 r23 r02 r03 c012 c023 ≅
    TripleComponent.right r01 r12 r23 r13 r03 c123 c013) (x : D) :
    TripleComponent.component r01 r12 r23 r02 r13 r03 c012 c123 c023 c013 a x =
      FiniteHigherCell.appIso (normalized r01 r12 r23 r02 r13 r03 c012 c123 c023 c013 a) x := by
  apply Iso.ext
  dsimp +instances [TripleComponent.component, FiniteHigherCell.appIso, normalized,
    ConstantIndexedCone.prependEqIso]
  simp only [Category.assoc]
  rfl

end TripleNaturality

namespace TripleNaturalityLaw
open CategoryTheory Bicategory SquareKit
open PseudofunctorMapping PseudofunctorPostcomposition PseudofunctorComposition
open scoped Pseudofunctor.StrongTrans
variable {A B C D : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B]
  [Bicategory.{0,0} C] [Bicategory.{0,0} D]
variable (r01 : Pseudofunctor B A) (r12 : Pseudofunctor C B)
  (r23 : Pseudofunctor D C) (r02 : Pseudofunctor C A)
  (r13 : Pseudofunctor D B) (r03 : Pseudofunctor D A)
  (c012 : r12.comp r01 ⟶ r02) (c123 : r23.comp r12 ⟶ r13)
  (c023 : r23.comp r02 ⟶ r03) (c013 : r13.comp r01 ⟶ r03)

open TripleNaturality FiniteHigherCell

theorem inverse_naturality {P Q : Pseudofunctor D A} {l r : P ⟶ Q}
    (m : l ⟶ r) {x y : D} (f : x ⟶ y) :
    m.as.app x ▷ Q.map f ≫ (r.naturality f).inv =
      (l.naturality f).inv ≫ P.map f ◁ m.as.app y := by
  have h := congrArg (fun z => (l.naturality f).inv ≫ z ≫ (r.naturality f).inv)
    (m.as.naturality f)
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc] using h.symm

theorem component_naturality
    (a : TripleComponent.left r01 r12 r23 r02 r03 c012 c023 ≅
      TripleComponent.right r01 r12 r23 r13 r03 c123 c013)
    {x y : D} (f : x ⟶ y) :
    (TripleComponent.component r01 r12 r23 r02 r13 r03 c012 c123 c023 c013 a x).hom ▷ r03.map f ≫
      (pasteSquare (mapSquare r01 (c123.naturality f).symm) (c013.naturality f).symm).hom =
    (pasteSquare (c012.naturality (r23.map f)).symm (c023.naturality f).symm).hom ≫
      r01.map (r12.map (r23.map f)) ◁
        (TripleComponent.component r01 r12 r23 r02 r13 r03 c012 c123 c023 c013 a y).hom := by
  rw [component_eq, component_eq]
  have h := inverse_naturality
    (normalized r01 r12 r23 r02 r13 r03 c012 c123 c023 c013 a).hom f
  dsimp +instances [normalizedLeft, ConstantIndexedCone.rebase,
    TripleComponent.right, preTrans, postTrans, pasteSquare, mapSquare] at h ⊢
  simpa only [Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_inv,
    FiniteHigherCell.appIso, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv,
    Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp_map,
    Category.assoc] using h

end TripleNaturalityLaw

namespace StrictRestrictionMap
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram IndexedCone
open IndexedConeMapping StrictRestrictionCone
open scoped Pseudofunctor.StrongTrans
variable {I J : Type} [PartialOrder I] [PartialOrder J] (F : Diagram I)
  (u : I) (f : J → I) (hf : StrictMono f) (hu : ∀ j, f j < u)
  {x y : F.fiber u}

def core (a : x ⟶ y) : ArrowCore (cone F u f hf hu x) (cone F u f hf hu y) where
  obj i := (F.restriction (hu i)).map a
  edge {_ j} h := ((F.comparison (hf h) (hu j)).hom.naturality a).symm

def arrow (a : x ⟶ y) : Arrow (cone F u f hf hu x) (cone F u f hf hu y) where
  toArrowCore := core F u f hf hu a
  coherence {i j k} h k₁ := by
    apply (IndexedConeComposition.coherence_iff h k₁ _).2
    exact TripleNaturalityLaw.component_naturality _ _ _ _ _ _ _ _ _ _
      (F.associativity (hf h) (hf k₁) (hu k)) a

def cell {a b : x ⟶ y} (m : a ⟶ b) : Cell (arrow F u f hf hu a) (arrow F u f hf hu b) where
  obj i := (F.restriction (hu i)).map₂ m
  edge {_ j} h := by
    let c := (F.comparison (hf h) (hu j)).hom
    have q := congrArg (fun z => (c.naturality a).inv ≫ z ≫ (c.naturality b).inv)
      (c.naturality_naturality m)
    dsimp +instances [c, arrow, core, cone, pairs, IndexedConeReindex.diagram,
      IndexedConeReindex.core, Pseudofunctor.comp] at q ⊢
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc]
      using q.symm

end StrictRestrictionMap

namespace StrictRestrictionFunctor
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram IndexedCone
open IndexedConeMapping IndexedConeBicategory StrictRestrictionCone StrictRestrictionMap
open scoped Pseudofunctor.StrongTrans
variable {I J : Type} [PartialOrder I] [PartialOrder J] (F : Diagram I)
  (u : I) (f : J → I) (hf : StrictMono f) (hu : ∀ j, f j < u)
  {x y : F.fiber u}

def mapId (x : F.fiber u) : arrow F u f hf hu (𝟙 x) ≅ 𝟙 (cone F u f hf hu x) :=
  cellIso (fun i => (F.restriction (hu i)).mapId x) (by
    intro i j h
    dsimp +instances [IndexedConeBicategory.categoryStruct, arrow, core, cone, pairs, IndexedConeIdentity.identity,
      IndexedConeIdentity.identityCore, FiniteHigherCell.identitySquare,
      IndexedConeReindex.diagram, IndexedConeReindex.core]
    rw [Pseudofunctor.StrongTrans.naturality_id_inv]
    simp only [Pseudofunctor.comp, Iso.trans_inv, PrelaxFunctor.map₂Iso_inv,
      comp_whiskerRight, Category.assoc]
    simp only [← comp_whiskerRight, ← PrelaxFunctor.map₂_comp]
    simp)

def mapComp {z : F.fiber u} (a : x ⟶ y) (b : y ⟶ z) :
    arrow F u f hf hu (a ≫ b) ≅ IndexedConeComposition.comp
      (arrow F u f hf hu a) (arrow F u f hf hu b) :=
  cellIso (fun i => (F.restriction (hu i)).mapComp a b) (by
    intro i j h
    rw [comp_edge]
    let R := F.restriction (hf h)
    let S := F.restriction (hu j)
    let T := F.restriction (hu i)
    let c : S.comp R ⟶ T := (F.comparison (hf h) (hu j)).hom
    change c.app x ◁ (T.mapComp a b).hom ≫
      (FiniteHigherCell.composeSquare R (Pseudofunctor.id (F.fiber (f i)))
        (c.naturality a).symm (c.naturality b).symm).hom =
      (c.naturality (a ≫ b)).inv ≫ R.map₂ (S.mapComp a b).hom ▷ c.app z
    dsimp only [FiniteHigherCell.composeSquare, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom]
    rw [Pseudofunctor.StrongTrans.naturality_comp_inv]
    simp only [Pseudofunctor.comp, Iso.trans_inv, PrelaxFunctor.map₂Iso_inv,
      comp_whiskerRight, Category.assoc]
    simp only [← comp_whiskerRight, ← PrelaxFunctor.map₂_comp]
    simp)

end StrictRestrictionFunctor

namespace StrictRestrictionPseudo
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram IndexedCone
open IndexedConeMapping IndexedConeBicategory StrictRestrictionCone StrictRestrictionMap
open scoped Pseudofunctor.StrongTrans
variable {I J : Type} [PartialOrder I] [PartialOrder J] (F : Diagram I)
  (u : I) (f : J → I) (hf : StrictMono f) (hu : ∀ j, f j < u)
  {x y : F.fiber u}

open StrictRestrictionFunctor

def restriction : Pseudofunctor (F.fiber u) (Cone (IndexedConeReindex.diagram f hf F)) where
  obj := cone F u f hf hu
  map := arrow F u f hf hu
  map₂ := cell F u f hf hu
  mapId := mapId F u f hf hu
  mapComp := mapComp F u f hf hu
  map₂_id a := Cell.ext _ _ (fun i => (F.restriction (hu i)).map₂_id a)
  map₂_comp m n := Cell.ext _ _ (fun i => (F.restriction (hu i)).map₂_comp m n)
  map₂_whisker_left := by
    intro x y z a b c m
    exact Cell.ext _ _ (fun i => (F.restriction (hu i)).map₂_whisker_left a m)
  map₂_whisker_right m a := Cell.ext _ _ (fun i => (F.restriction (hu i)).map₂_whisker_right m a)
  map₂_associator a b c := Cell.ext _ _ (fun i => (F.restriction (hu i)).map₂_associator a b c)
  map₂_left_unitor a := Cell.ext _ _ (fun i => (F.restriction (hu i)).map₂_left_unitor a)
  map₂_right_unitor a := Cell.ext _ _ (fun i => (F.restriction (hu i)).map₂_right_unitor a)

end StrictRestrictionPseudo

end SquareKit.FiniteOverlap
