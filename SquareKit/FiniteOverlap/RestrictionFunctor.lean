import SquareKit.FiniteOverlap.RestrictionCells

/-! The full restriction pseudofunctor with its chosen components. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section
namespace SquareKit.FiniteOverlap

namespace RestrictionComponents
open CategoryTheory Bicategory SquareKit IndexedDiagram
open ClosedRestriction ClosedRestrictionSquare ClosedRestrictionComparison
open ClosedRestrictionComparisonComputation
open scoped Pseudofunctor.StrongTrans
variable {A B : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B]

def copy {P Q : Pseudofunctor A B} (c : P ⟶ Q)
    (app : ∀ x, P.obj x ⟶ Q.obj x)
    (natInv : ∀ {x y} (a : x ⟶ y), app x ≫ Q.map a ≅ P.map a ≫ app y)
    (ha : c.app = app) (hn : ∀ {x y} (a : x ⟶ y), HEq (c.naturality a).symm (natInv a)) : P ⟶ Q := by
  refine {
    app := app
    naturality := fun a => (natInv a).symm
    naturality_naturality := ?_
    naturality_id := ?_
    naturality_comp := ?_ }
  all_goals
    cases ha
    have hn' : @natInv = (fun {x y} (a : x ⟶ y) => (c.naturality a).symm) := by
      funext x y a
      exact (eq_of_heq (hn a)).symm
    cases hn'
  · exact @c.naturality_naturality
  · exact c.naturality_id
  · exact @c.naturality_comp

variable {I : Type} [PartialOrder I] (F : Diagram I) (u : I) {v w : I} (hw : w ≤ u) (h : v < w)
def comparisonTrans : (vertexPseudo F u w hw).comp (F.restriction h) ⟶
    vertexPseudo F u v (le_trans h.le hw) :=
  copy (comparison F u hw h).hom (fun x => edge F u x hw h)
    (fun a => square F u a hw h) (funext (comparison_app F u hw h))
    (fun a => comparison_square F u hw h a)

end RestrictionComponents

namespace ClosedRestrictionFunctor
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram IndexedCone
open IndexedConeMapping IndexedConeBicategory ClosedRestrictionCone ClosedRestrictionMap
open ClosedRestriction RestrictionComponents
open scoped Pseudofunctor.StrongTrans
variable {I J : Type} [PartialOrder I] [PartialOrder J] (F : Diagram I)
  (u : I) (f : J → I) (hf : StrictMono f) (hu : ∀ j, f j ≤ u)
  {x y : F.fiber u}

def mapId (x : F.fiber u) : arrow F u (𝟙 x) f hf hu ≅ 𝟙 (cone F u x f hf hu) :=
  cellIso (fun i => (vertexPseudo F u (f i) (hu i)).mapId x) (by
    intro i j h
    let R := F.restriction (hf h)
    let S := vertexPseudo F u (f j) (hu j)
    let T := vertexPseudo F u (f i) (hu i)
    let c : S.comp R ⟶ T := comparisonTrans F u (hu j) (hf h)
    change c.app x ◁ (T.mapId x).hom ≫
      (FiniteHigherCell.identitySquare R (Pseudofunctor.id (F.fiber (f i))) (c.app x)).hom =
      (c.naturality (𝟙 x)).inv ≫ R.map₂ (S.mapId x).hom ▷ c.app x
    dsimp only [FiniteHigherCell.identitySquare, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom]
    rw [Pseudofunctor.StrongTrans.naturality_id_inv]
    simp only [Pseudofunctor.comp, Iso.trans_inv, PrelaxFunctor.map₂Iso_inv,
      comp_whiskerRight, Category.assoc]
    simp only [← comp_whiskerRight, ← PrelaxFunctor.map₂_comp]
    simp)

def mapComp {z : F.fiber u} (a : x ⟶ y) (b : y ⟶ z) :
    arrow F u (a ≫ b) f hf hu ≅ IndexedConeComposition.comp
      (arrow F u a f hf hu) (arrow F u b f hf hu) :=
  cellIso (fun i => (vertexPseudo F u (f i) (hu i)).mapComp a b) (by
    intro i j h
    rw [comp_edge]
    let R := F.restriction (hf h)
    let S := vertexPseudo F u (f j) (hu j)
    let T := vertexPseudo F u (f i) (hu i)
    let c : S.comp R ⟶ T := comparisonTrans F u (hu j) (hf h)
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

end ClosedRestrictionFunctor

namespace ClosedRestrictionPseudo
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram IndexedCone
open IndexedConeMapping IndexedConeBicategory ClosedRestrictionCone ClosedRestrictionMap ClosedRestriction ClosedRestrictionCellEndpoint
open scoped Pseudofunctor.StrongTrans
variable {I J : Type} [PartialOrder I] [PartialOrder J] (F : Diagram I)
  (u : I) (f : J → I) (hf : StrictMono f) (hu : ∀ j, f j ≤ u)
  {x y : F.fiber u}

open ClosedRestrictionFunctor

def restriction : Pseudofunctor (F.fiber u) (Cone (IndexedConeReindex.diagram f hf F)) where
  obj := fun x => cone F u x f hf hu
  map := fun a => arrow F u a f hf hu
  map₂ := fun m => cell F u m f hf hu
  mapId := mapId F u f hf hu
  mapComp := mapComp F u f hf hu
  map₂_id a := Cell.ext _ _ (fun i => (vertexPseudo F u (f i) (hu i)).map₂_id a)
  map₂_comp m n := Cell.ext _ _ (fun i => (vertexPseudo F u (f i) (hu i)).map₂_comp m n)
  map₂_whisker_left := by
    intro x y z a b c m
    exact Cell.ext _ _ (fun i => (vertexPseudo F u (f i) (hu i)).map₂_whisker_left a m)
  map₂_whisker_right m a := Cell.ext _ _ (fun i => (vertexPseudo F u (f i) (hu i)).map₂_whisker_right m a)
  map₂_associator a b c := Cell.ext _ _ (fun i => (vertexPseudo F u (f i) (hu i)).map₂_associator a b c)
  map₂_left_unitor a := Cell.ext _ _ (fun i => (vertexPseudo F u (f i) (hu i)).map₂_left_unitor a)
  map₂_right_unitor a := Cell.ext _ _ (fun i => (vertexPseudo F u (f i) (hu i)).map₂_right_unitor a)

end ClosedRestrictionPseudo

end SquareKit.FiniteOverlap
