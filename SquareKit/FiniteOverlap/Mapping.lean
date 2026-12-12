import SquareKit.FiniteHigherMappingBicategory
import SquareKit.FiniteOverlap.PointwiseInverse

/-! Weak maps and the bicategory of transformations and modifications. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section
namespace SquareKit.FiniteOverlap

namespace IndexedMap
open CategoryTheory Bicategory SquareKit HigherCategory
open scoped Pseudofunctor.StrongTrans
open IndexedDiagram
variable {I : Type} [PartialOrder I]

def triangleDiagram (F : IndexedDiagram.Core I) {i j k : I} (hij : i < j) (hjk : j < k) : FullDiagram.{0,0,0} where
  top := F.fiber k
  left := F.fiber j
  right := F.fiber j
  empty := F.fiber i
  rL := F.restriction hjk
  rR := F.restriction hjk
  r0 := F.restriction (lt_trans hij hjk)
  sL := F.restriction hij
  sR := F.restriction hij
  cL := F.comparison hij hjk
  cR := F.comparison hij hjk

structure RawMap (F T : IndexedDiagram.Core I) where
  obj (i : I) : Pseudofunctor (F.fiber i) (T.fiber i)
  edge {i j : I} (hij : i < j) :
    Bicategory.Equivalence ((F.restriction hij).comp (obj i)) ((obj j).comp (T.restriction hij))

def RawMap.triangle {F T : IndexedDiagram.Core I} (H : RawMap F T) {i j k : I} (hij : i < j) (hjk : j < k) :
    FiniteHigherMap.MapCore (triangleDiagram F hij hjk) (triangleDiagram T hij hjk) where
  top := H.obj k
  left := H.obj j
  right := H.obj j
  empty := H.obj i
  topLeft := H.edge hjk
  topRight := H.edge hjk
  topEmpty := H.edge (lt_trans hij hjk)
  leftEmpty := H.edge hij
  rightEmpty := H.edge hij

/-- Pair data only. The triple compatibility equation is still needed before
these can be admitted as maps of indexed diagrams. -/
structure PairData (F T : IndexedDiagram.Core I) extends RawMap F T where
  pair {i j k : I} (hij : i < j) (hjk : j < k) :
    FiniteHigherMap.leftDirect (toRawMap.triangle hij hjk) ≅
      FiniteHigherMap.leftPasted (toRawMap.triangle hij hjk)

end IndexedMap
namespace IndexedMapTriple
open CategoryTheory Bicategory SquareKit HigherCategory
open scoped Pseudofunctor.StrongTrans
open IndexedDiagram IndexedMap FiniteHigherCell
variable {I : Type} [PartialOrder I] {F T : IndexedDiagram.Core I}

def triangleMap (H : PairData F T) {i j k : I} (hij : i < j) (hjk : j < k) :
    FiniteHigherMap.Map (F := triangleDiagram F hij hjk) (T := triangleDiagram T hij hjk) where
  toMapCore := H.toRawMap.triangle hij hjk
  leftCoherence := H.pair hij hjk
  rightCoherence := H.pair hij hjk

def chi (H : PairData F T) {i j k : I} (hij : i < j) (hjk : j < k) (x : F.fiber k) :
    (H.obj i).map ((F.comparison hij hjk).hom.app x) ≫ (H.edge (lt_trans hij hjk)).hom.app x ≅
      (H.edge hij).hom.app ((F.restriction hjk).obj x) ≫
        (T.restriction hij).map ((H.edge hjk).hom.app x) ≫
          (T.comparison hij hjk).hom.app ((H.obj k).obj x) :=
  leftChi (triangleMap H hij hjk) x

variable (H : PairData F T) {i j k l : I}
  (hij : i < j) (hjk : j < k) (hkl : k < l) (x : F.fiber l)
set_option quotPrecheck false
local notation "f0" => (H.obj i)
local notation "s01" => (T.restriction hij)
local notation "c012" => ((F.comparison hij hjk).hom.app ((F.restriction hkl).obj x))
local notation "c023" => ((F.comparison (lt_trans hij hjk) hkl).hom.app x)
local notation "c123" => ((F.comparison hjk hkl).hom.app x)
local notation "c013" => ((F.comparison hij (lt_trans hjk hkl)).hom.app x)
local notation "e01" => ((H.edge hij).hom.app ((F.restriction hjk).obj ((F.restriction hkl).obj x)))
local notation "e02" => ((H.edge (lt_trans hij hjk)).hom.app ((F.restriction hkl).obj x))
local notation "e03" => ((H.edge (lt_trans (lt_trans hij hjk) hkl)).hom.app x)
local notation "e12" => ((H.edge hjk).hom.app ((F.restriction hkl).obj x))
local notation "e13" => ((H.edge (lt_trans hjk hkl)).hom.app x)
local notation "e23" => ((H.edge hkl).hom.app x)
local notation "d012" => ((T.comparison hij hjk).hom.app ((H.obj k).obj ((F.restriction hkl).obj x)))
local notation "d023" => ((T.comparison (lt_trans hij hjk) hkl).hom.app ((H.obj l).obj x))
local notation "d123" => ((T.comparison hjk hkl).hom.app ((H.obj l).obj x))
local notation "d013" => ((T.comparison hij (lt_trans hjk hkl)).hom.app ((H.obj l).obj x))

def source := ((f0).map c012 ≫ (f0).map c023) ≫ e03

def leftExpanded := (e01 ≫ ((s01).map e12 ≫ d012)) ≫
  ((T.restriction (lt_trans hij hjk)).map e23 ≫ d023)

def finalExpanded := e01 ≫ ((s01).map e12 ≫
  ((s01).map ((T.restriction hjk).map e23) ≫ ((s01).map d123 ≫ d013)))

def leftExpansion : source H hij hjk hkl x ≅ leftExpanded H hij hjk hkl x :=
  (α_ _ _ _) ≪≫ whiskerLeftIso _ (chi H (lt_trans hij hjk) hkl x) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (chi H hij hjk ((F.restriction hkl).obj x)) _

def targetComparison : leftExpanded H hij hjk hkl x ≅ finalExpanded H hij hjk hkl x :=
  (α_ _ _ _) ≪≫ whiskerLeftIso _ ((α_ _ _ _) ≪≫ whiskerLeftIso _ (
    (α_ _ _ _).symm ≪≫
    whiskerRightIso ((T.comparison hij hjk).hom.naturality e23).symm _ ≪≫
    (α_ _ _ _) ≪≫ whiskerLeftIso _
      (TripleComponent.component _ _ _ _ _ _ _ _ _ _
        (T.associativity hij hjk hkl) ((H.obj l).obj x))))

def rightSource := ((f0).map ((F.restriction hij).map c123) ≫ (f0).map c013) ≫ e03

def sourceComparison : source H hij hjk hkl x ≅ rightSource H hij hjk hkl x :=
  whiskerRightIso (mapSquare f0
    (TripleComponent.component _ _ _ _ _ _ _ _ _ _
      (F.associativity hij hjk hkl) x)) _

def mappedPair : (s01).map ((H.obj j).map c123) ≫ (s01).map e13 ≅
    (s01).map e12 ≫ ((s01).map ((T.restriction hjk).map e23) ≫ (s01).map d123) :=
  mapSquare s01 (chi H hjk hkl x) ≪≫
    whiskerLeftIso _ ((s01).mapComp _ _)

def rightExpansion : rightSource H hij hjk hkl x ≅ finalExpanded H hij hjk hkl x :=
  (α_ _ _ _) ≪≫ whiskerLeftIso _ (chi H hij (lt_trans hjk hkl) x) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso ((H.edge hij).hom.naturality c123) _ ≪≫
    (α_ _ _ _) ≪≫ whiskerLeftIso _ (
      (α_ _ _ _).symm ≪≫ whiskerRightIso (mappedPair H hij hjk hkl x) _ ≪≫
      (α_ _ _ _) ≪≫ whiskerLeftIso _ (α_ _ _ _))

def Compatible : Prop :=
  leftExpansion H hij hjk hkl x ≪≫ targetComparison H hij hjk hkl x =
    sourceComparison H hij hjk hkl x ≪≫ rightExpansion H hij hjk hkl x
end IndexedMapTriple
namespace IndexedMapTriple
open CategoryTheory Bicategory SquareKit HigherCategory
open scoped Pseudofunctor.StrongTrans
open IndexedDiagram IndexedMap
variable {I : Type} [PartialOrder I]
/-- A weak map with an invertible modification on each triangle. The triple
equation compares the source and target associators after pasting. -/
structure Map (F T : Diagram I) extends PairData F.toCore T.toCore where
  triple {i j k l : I} (hij : i < j) (hjk : j < k) (hkl : k < l) (x : F.fiber l) :
    Compatible toPairData hij hjk hkl x

end IndexedMapTriple

namespace IndexedMapping
open CategoryTheory Bicategory SquareKit HigherCategory
open SquareKit.PseudofunctorMapping SquareKit.PseudofunctorPostcomposition
open scoped Pseudofunctor.StrongTrans
open IndexedDiagram IndexedMap IndexedMapTriple
variable {I : Type} [PartialOrder I] {F T : Diagram I}

structure ArrowCore (H K : Map F T) where
  obj (i : I) : H.obj i ⟶ K.obj i
  edge {i j : I} (h : i < j) :
    (H.edge h).hom ≫ postTrans (T.restriction h) (obj j) ≅
      preTrans (F.restriction h) (obj i) ≫ (K.edge h).hom

def ArrowCore.triangle {H K : Map F T} (a : ArrowCore H K)
    {i j k : I} (hij : i < j) (hjk : j < k) :
    FiniteHigherCell.ArrowCore (triangleMap H.toPairData hij hjk)
      (triangleMap K.toPairData hij hjk) where
  top := a.obj k
  left := a.obj j
  right := a.obj j
  empty := a.obj i
  topLeft := a.edge hjk
  topRight := a.edge hjk
  topEmpty := a.edge (lt_trans hij hjk)
  leftEmpty := a.edge hij
  rightEmpty := a.edge hij

/-- A strong transformation with a square at each restriction and a pasting
equation at each triangle. -/
structure Arrow (H K : Map F T) extends ArrowCore H K where
  pair {i j k : I} (hij : i < j) (hjk : j < k) (x : F.fiber k) :
    (FiniteHigherCell.leftChi (triangleMap H.toPairData hij hjk) x).hom ▷
        (T.restriction (lt_trans hij hjk)).map ((obj k).app x) ≫
      (FiniteHigherCell.leftPastedSquare (toArrowCore.triangle hij hjk) x).hom =
    (FiniteHigherCell.leftDirectSquare (toArrowCore.triangle hij hjk) x).hom ≫
      (obj i).app ((F.restriction hij).obj ((F.restriction hjk).obj x)) ◁
        (FiniteHigherCell.leftChi (triangleMap K.toPairData hij hjk) x).hom

def Arrow.triangle {H K : Map F T} (a : Arrow H K)
    {i j k : I} (hij : i < j) (hjk : j < k) :
    FiniteHigherCell.Arrow (triangleMap H.toPairData hij hjk)
      (triangleMap K.toPairData hij hjk) where
  toArrowCore := a.toArrowCore.triangle hij hjk
  leftCoherence := a.pair hij hjk
  rightCoherence := a.pair hij hjk

/-- A modification between strong transformations, compatible with every edge square. -/
structure Cell {H K : Map F T} (a b : Arrow H K) where
  obj (i : I) : a.obj i ⟶ b.obj i
  edge {i j : I} (h : i < j) :
    (a.edge h).hom ≫ (preMod (F.restriction h) (obj i) ▷ (K.edge h).hom) =
      ((H.edge h).hom ◁ postMod (T.restriction h) (obj j)) ≫ (b.edge h).hom

@[ext] theorem Cell.ext {H K : Map F T} {a b : Arrow H K} {m n : Cell a b}
    (h : ∀ i, m.obj i = n.obj i) : m = n := by
  have h' := funext h
  cases m; cases n; cases h'; rfl

def cellId {H K : Map F T} (a : Arrow H K) : Cell a a where
  obj i := 𝟙 (a.obj i)
  edge h := by
    change (a.edge h).hom ≫ ((pre (F.restriction h)).map₂ (𝟙 _) ▷ _) =
      (_ ◁ (post (T.restriction h)).map₂ (𝟙 _)) ≫ _
    simp
    exact Category.comp_id _

def cellComp {H K : Map F T} {a b c : Arrow H K} (m : Cell a b) (n : Cell b c) : Cell a c where
  obj i := m.obj i ≫ n.obj i
  edge h := by
    change (a.edge h).hom ≫ ((pre (F.restriction h)).map₂ (_ ≫ _) ▷ _) =
      (_ ◁ (post (T.restriction h)).map₂ (_ ≫ _)) ≫ _
    simp only [PrelaxFunctor.map₂_comp, comp_whiskerRight, whiskerLeft_comp]
    exact FiniteHigherCell.square_comp (m.edge h) (n.edge h)

instance homCategory (H K : Map F T) : Category (Arrow H K) where
  Hom := Cell
  id := cellId
  comp := cellComp
  id_comp _ := Cell.ext (fun _ => Category.id_comp _)
  comp_id _ := Cell.ext (fun _ => Category.comp_id _)
  assoc _ _ _ := Cell.ext (fun _ => Category.assoc _ _ _)

def arrowCoreId (H : Map F T) : ArrowCore H H where
  obj i := 𝟙 (H.obj i)
  edge h := FiniteHigherCell.identitySquare (pre (F.restriction h))
    (post (T.restriction h)) (H.edge h).hom

def arrowId (H : Map F T) : Arrow H H where
  toArrowCore := arrowCoreId H
  pair hij hjk x := (FiniteHigherCell.arrowId (triangleMap H.toPairData hij hjk)).leftCoherence x

def arrowCoreComp {H K J : Map F T} (a : Arrow H K) (b : Arrow K J) : ArrowCore H J where
  obj i := a.obj i ≫ b.obj i
  edge h := FiniteHigherCell.composeSquare (pre (F.restriction h))
    (post (T.restriction h)) (a.edge h) (b.edge h)

def arrowComp {H K J : Map F T} (a : Arrow H K) (b : Arrow K J) : Arrow H J where
  toArrowCore := arrowCoreComp a b
  pair hij hjk x := (FiniteHigherCell.arrowComp (a.triangle hij hjk) (b.triangle hij hjk)).leftCoherence x

end IndexedMapping

namespace IndexedMapping
open CategoryTheory Bicategory SquareKit HigherCategory
open SquareKit.PseudofunctorMapping SquareKit.PseudofunctorPostcomposition
open scoped Pseudofunctor.StrongTrans
open IndexedDiagram IndexedMapTriple
variable {I : Type} [PartialOrder I] {F T : Diagram I}
variable {H K J L : Map F T}

def edgeObj (H : Map F T) {i j : I} (h : i < j) :
    BicategoryIsoComma.Obj (pre (F.restriction h)) (post (T.restriction h)) :=
  ⟨H.obj i, H.obj j, H.edge h⟩

def edgeArrow (a : Arrow H K) {i j : I} (h : i < j) :
    BicategoryIsoComma.Arrow (edgeObj H h) (edgeObj K h) :=
  ⟨a.obj i, a.obj j, (a.edge h).symm⟩

def edgeCell {a b : Arrow H K} (m : Cell a b) {i j : I} (h : i < j) :
    BicategoryIsoComma.Cell (edgeArrow a h) (edgeArrow b h) :=
  ⟨m.obj i, m.obj j, (FiniteHigherCell.Edge.square_compat_iff (a.edge h) (b.edge h) _ _).mp (m.edge h)⟩

def cellWhiskerLeft (a : Arrow H K) {b c : Arrow K J} (m : Cell b c) :
    Cell (arrowComp a b) (arrowComp a c) where
  obj i := a.obj i ◁ m.obj i
  edge h := FiniteHigherCell.Edge.whisker_left (edgeArrow a h) (edgeCell m h)

def cellWhiskerRight {a b : Arrow H K} (m : Cell a b) (c : Arrow K J) :
    Cell (arrowComp a c) (arrowComp b c) where
  obj i := m.obj i ▷ c.obj i
  edge h := FiniteHigherCell.Edge.whisker_right (edgeCell m h) (edgeArrow c h)

def cellIso {a b : Arrow H K} (e : ∀ i, a.obj i ≅ b.obj i)
    (he : ∀ {i j : I} (h : i < j),
      (a.edge h).hom ≫ (preMod (F.restriction h) (e i).hom ▷ (K.edge h).hom) =
        ((H.edge h).hom ◁ postMod (T.restriction h) (e j).hom) ≫ (b.edge h).hom) : a ≅ b where
  hom := ⟨fun i => (e i).hom, he⟩
  inv := {
    obj i := (e i).inv
    edge {i j} h := FiniteHigherCell.Edge.inverse (f := edgeArrow a h) (g := edgeArrow b h) (e i) (e j) (he h)
  }
  hom_inv_id := Cell.ext (fun i => (e i).hom_inv_id)
  inv_hom_id := Cell.ext (fun i => (e i).inv_hom_id)

def arrowLeftUnitor (a : Arrow H K) : arrowComp (arrowId H) a ≅ a :=
  cellIso (fun i => λ_ (a.obj i)) (fun h => FiniteHigherCell.Edge.left_unitor (edgeArrow a h))

def arrowRightUnitor (a : Arrow H K) : arrowComp a (arrowId K) ≅ a :=
  cellIso (fun i => ρ_ (a.obj i)) (fun h => FiniteHigherCell.Edge.right_unitor (edgeArrow a h))

def arrowAssociator (a : Arrow H K) (b : Arrow K J) (c : Arrow J L) :
    arrowComp (arrowComp a b) c ≅ arrowComp a (arrowComp b c) :=
  cellIso (fun i => α_ (a.obj i) (b.obj i) (c.obj i))
    (fun h => FiniteHigherCell.Edge.associator (edgeArrow a h) (edgeArrow b h) (edgeArrow c h))

instance categoryStruct : CategoryStruct (Map F T) where
  Hom := Arrow
  id := arrowId
  comp := arrowComp

instance bicategory : Bicategory (Map F T) where
  homCategory := homCategory
  whiskerLeft := cellWhiskerLeft
  whiskerRight := cellWhiskerRight
  associator := arrowAssociator
  leftUnitor := arrowLeftUnitor
  rightUnitor := arrowRightUnitor
  whiskerLeft_id _ _ := Cell.ext (fun _ => whiskerLeft_id _ _)
  whiskerLeft_comp := by intros; exact Cell.ext (fun _ => whiskerLeft_comp _ _ _)
  id_whiskerLeft _ := Cell.ext (fun _ => id_whiskerLeft _)
  comp_whiskerLeft := by intros; exact Cell.ext (fun _ => comp_whiskerLeft _ _ _)
  id_whiskerRight _ _ := Cell.ext (fun _ => id_whiskerRight _ _)
  comp_whiskerRight _ _ _ := Cell.ext (fun _ => comp_whiskerRight _ _ _)
  whiskerRight_id _ := Cell.ext (fun _ => whiskerRight_id _)
  whiskerRight_comp _ _ _ := Cell.ext (fun _ => whiskerRight_comp _ _ _)
  whisker_assoc := by intros; exact Cell.ext (fun _ => whisker_assoc _ _ _)
  whisker_exchange _ _ := Cell.ext (fun _ => whisker_exchange _ _)
  pentagon _ _ _ _ := Cell.ext (fun _ => pentagon _ _ _ _)
  triangle _ _ := Cell.ext (fun _ => triangle _ _)

def evaluate (i : I) : Pseudofunctor (Map F T) (Pseudofunctor (F.fiber i) (T.fiber i)) where
  obj H := (H.obj i)
  map a := (a.obj i)
  map₂ m := (m.obj i)
  mapId H := Iso.refl _
  mapComp a b := Iso.refl _
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  map₂_whisker_left := by
    intro a b c f g h η
    change (f.obj i) ◁ (η.obj i) = 𝟙 _ ≫ (f.obj i) ◁ (η.obj i) ≫ 𝟙 _
    simp
  map₂_whisker_right := by
    intro a b c f g η h
    change (η.obj i) ▷ (h.obj i) = 𝟙 _ ≫ (η.obj i) ▷ (h.obj i) ≫ 𝟙 _
    simp
  map₂_associator := by
    intro a b c d f g h
    change (α_ (f.obj i) (g.obj i) (h.obj i)).hom = 𝟙 _ ≫ 𝟙 _ ▷ (h.obj i) ≫
      (α_ (f.obj i) (g.obj i) (h.obj i)).hom ≫ (f.obj i) ◁ 𝟙 _ ≫ 𝟙 _
    simp
  map₂_left_unitor := by
    intro a b f
    change (λ_ (f.obj i)).hom = 𝟙 _ ≫ 𝟙 _ ▷ (f.obj i) ≫ (λ_ (f.obj i)).hom
    simp
  map₂_right_unitor := by
    intro a b f
    change (ρ_ (f.obj i)).hom = 𝟙 _ ≫ (f.obj i) ◁ 𝟙 _ ≫ (ρ_ (f.obj i)).hom
    simp

end IndexedMapping

end SquareKit.FiniteOverlap
