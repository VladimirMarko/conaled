import SquareKit.FiniteOverlap.PointwiseInverse

/-! Arrows and modifications of cones with their bicategory laws. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section
namespace SquareKit.FiniteOverlap

namespace IndexedConeMapping
open CategoryTheory Bicategory SquareKit IndexedDiagram IndexedCone
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] {F : Diagram I} (P Q : Cone F)

structure ArrowCore where
  obj (i : I) : P.obj i ⟶ Q.obj i
  edge {i j : I} (h : i < j) :
    P.edge h ≫ obj i ≅ (F.restriction h).map (obj j) ≫ Q.edge h

variable {P Q} (a : ArrowCore P Q) {i j k : I} (hij : i < j) (hjk : j < k)

def source := ((F.comparison hij hjk).hom.app (P.obj k) ≫ P.edge (lt_trans hij hjk)) ≫ a.obj i

def target := (F.restriction hij).map ((F.restriction hjk).map (a.obj k)) ≫
  ((F.restriction hij).map (Q.edge hjk) ≫ Q.edge hij)

def leftPair : source a hij hjk ≅ target a hij hjk :=
  whiskerRightIso (P.pair hij hjk) _ ≪≫ (α_ _ _ _) ≪≫
  whiskerLeftIso _ (a.edge hij) ≪≫ (α_ _ _ _).symm ≪≫
  whiskerRightIso (((F.restriction hij).mapComp _ _).symm ≪≫
    (F.restriction hij).map₂Iso (a.edge hjk) ≪≫ (F.restriction hij).mapComp _ _) _ ≪≫
  (α_ _ _ _)

def rightPair : source a hij hjk ≅ target a hij hjk :=
  (α_ _ _ _) ≪≫ whiskerLeftIso _ (a.edge (lt_trans hij hjk)) ≪≫
  (α_ _ _ _).symm ≪≫ whiskerRightIso
    ((F.comparison hij hjk).hom.naturality (a.obj k)).symm _ ≪≫
  (α_ _ _ _) ≪≫ whiskerLeftIso _ (Q.pair hij hjk)

structure Arrow (P Q : Cone F) extends ArrowCore P Q where
  coherence {i j k : I} (hij : i < j) (hjk : j < k) :
    leftPair toArrowCore hij hjk = rightPair toArrowCore hij hjk

structure Cell {P Q : Cone F} (a b : Arrow P Q) where
  obj (i : I) : a.obj i ⟶ b.obj i
  edge {i j : I} (h : i < j) :
    P.edge h ◁ obj i ≫ (b.edge h).hom =
      (a.edge h).hom ≫ (F.restriction h).map₂ (obj j) ▷ Q.edge h

@[ext] theorem Cell.ext {a b : Arrow P Q} (m n : Cell a b) (h : ∀ i, m.obj i = n.obj i) : m = n := by
  cases m; cases n; congr; funext i; exact h i

def Cell.id (a : Arrow P Q) : Cell a a where
  obj i := 𝟙 (a.obj i)
  edge h := by simp

def Cell.comp {a b c : Arrow P Q} (m : Cell a b) (n : Cell b c) : Cell a c where
  obj i := m.obj i ≫ n.obj i
  edge h := by
    rw [whiskerLeft_comp, Category.assoc, n.edge, ← Category.assoc, m.edge]
    simp only [Category.assoc, PrelaxFunctor.map₂_comp, comp_whiskerRight]

instance homCategory (P Q : Cone F) : Category (Arrow P Q) where
  Hom := Cell
  id := Cell.id
  comp := Cell.comp
  id_comp := by intros; apply Cell.ext; intro i; exact Category.id_comp _
  comp_id := by intros; apply Cell.ext; intro i; exact Category.comp_id _
  assoc := by intros; apply Cell.ext; intro i; exact Category.assoc _ _ _
end IndexedConeMapping

namespace IndexedConeIdentity
open CategoryTheory Bicategory SquareKit IndexedDiagram IndexedCone IndexedConeMapping
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] {F : Diagram I} (P : Cone F)

def identityCore : ArrowCore P P where
  obj i := 𝟙 (P.obj i)
  edge h := FiniteHigherCell.identitySquare (F.restriction h) (Pseudofunctor.id _) (P.edge h)

def identity : Arrow P P where
  toArrowCore := identityCore P
  coherence hij hjk := by
    apply Iso.ext
    dsimp +instances [IndexedConeMapping.source, IndexedConeMapping.target,
      leftPair, rightPair, identityCore, FiniteHigherCell.identitySquare]
    simp [Pseudofunctor.comp]
    dsimp +instances
    bicategory
    simp [Pseudofunctor.StrongTrans.naturality_id_inv, Pseudofunctor.comp, Category.assoc,
      PrelaxFunctor.map₂_iso_inv, ← inv_whiskerRight]
    simp only [inv_whiskerRight]
    simp only [← comp_whiskerRight_assoc]
    simp only [← comp_whiskerRight]
    simp only [← whiskerRight_comp, ← whiskerRight_comp_assoc]
    rw [← whisker_exchange]
    simp

end IndexedConeIdentity

namespace IndexedConeComposition
open CategoryTheory Bicategory SquareKit IndexedDiagram IndexedCone IndexedConeMapping
open FiniteHigherCell
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] {F : Diagram I} {P Q R : Cone F}

def coreComp (a : ArrowCore P Q) (b : ArrowCore Q R) : ArrowCore P R where
  obj i := a.obj i ≫ b.obj i
  edge h := adjustSquare (stackSquare (a.edge h) (b.edge h))
    ((F.restriction h).mapComp (a.obj _) (b.obj _)) (Iso.refl _)

variable (a : ArrowCore P Q) {i j k : I} (hij : i < j) (hjk : j < k)
def direct :
    ((F.comparison hij hjk).hom.app (P.obj k) ≫ P.edge (lt_trans hij hjk)) ≫ a.obj i ≅
    (F.restriction hij).map ((F.restriction hjk).map (a.obj k)) ≫
      ((F.comparison hij hjk).hom.app (Q.obj k) ≫ Q.edge (lt_trans hij hjk)) :=
  pasteSquare ((F.comparison hij hjk).hom.naturality (a.obj k)).symm (a.edge (lt_trans hij hjk))

def pasted :
    ((F.restriction hij).map (P.edge hjk) ≫ P.edge hij) ≫ a.obj i ≅
    (F.restriction hij).map ((F.restriction hjk).map (a.obj k)) ≫
      ((F.restriction hij).map (Q.edge hjk) ≫ Q.edge hij) :=
  pasteSquare (mapSquare (F.restriction hij) (a.edge hjk)) (a.edge hij)

theorem coherence_iff (a : ArrowCore P Q) :
    leftPair a hij hjk = rightPair a hij hjk ↔
    (P.pair hij hjk).hom ▷ a.obj i ≫ (pasted a hij hjk).hom =
      (direct a hij hjk).hom ≫
        (F.restriction hij).map ((F.restriction hjk).map (a.obj k)) ◁ (Q.pair hij hjk).hom := by
  rw [Iso.ext_iff]
  dsimp only [IndexedConeMapping.source, IndexedConeMapping.target,
    leftPair, rightPair, direct, pasted, pasteSquare, mapSquare]
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  rfl

theorem coherence (a : Arrow P Q) :
    (P.pair hij hjk).hom ▷ a.obj i ≫ (pasted a.toArrowCore hij hjk).hom =
      (direct a.toArrowCore hij hjk).hom ≫
        (F.restriction hij).map ((F.restriction hjk).map (a.obj k)) ◁ (Q.pair hij hjk).hom := by
  have h := congrArg Iso.hom (a.coherence hij hjk)
  dsimp only [IndexedConeMapping.source, IndexedConeMapping.target,
    leftPair, rightPair, direct, pasted, pasteSquare, mapSquare] at h ⊢
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc] at h ⊢
  exact h

theorem direct_comp (a : ArrowCore P Q) (b : ArrowCore Q R) :
    direct (coreComp a b) hij hjk =
      adjustSquare (stackSquare (direct a hij hjk) (direct b hij hjk))
        (((F.restriction hjk).comp (F.restriction hij)).mapComp (a.obj k) (b.obj k)) (Iso.refl _) := by
  change pasteSquare ((F.comparison hij hjk).hom.naturality (a.obj k ≫ b.obj k)).symm
    (adjustSquare (stackSquare (a.edge _) (b.edge _)) ((F.restriction _).mapComp _ _) (Iso.refl _)) = _
  rw [naturality_symm_comp, pasteSquare_adjustSquare, ← pasteSquare_stackSquare]
  rfl

theorem pasted_comp (a : ArrowCore P Q) (b : ArrowCore Q R) :
    pasted (coreComp a b) hij hjk =
      adjustSquare (stackSquare (pasted a hij hjk) (pasted b hij hjk))
        (((F.restriction hjk).comp (F.restriction hij)).mapComp (a.obj k) (b.obj k)) (Iso.refl _) := by
  change pasteSquare (mapSquare (F.restriction hij)
    (adjustSquare (stackSquare (a.edge hjk) (b.edge hjk)) ((F.restriction hjk).mapComp _ _) (Iso.refl _)))
    (adjustSquare (stackSquare (a.edge hij) (b.edge hij)) ((F.restriction hij).mapComp _ _) (Iso.refl _)) = _
  rw [mapSquare_adjustSquare]
  have hm := mapSquare_stackSquare (F.restriction hij) (a.edge hjk) (b.edge hjk)
  change mapSquare (F.restriction hij) (stackSquare (a.edge hjk) (b.edge hjk)) =
    adjustSquare (stackSquare (mapSquare (F.restriction hij) (a.edge hjk))
      (mapSquare (F.restriction hij) (b.edge hjk)))
      ((F.restriction hij).mapComp ((F.restriction hjk).map (a.obj k)) ((F.restriction hjk).map (b.obj k)))
      ((F.restriction hij).mapComp (a.obj j) (b.obj j)) at hm
  rw [hm, adjustSquare_trans, map₂Iso_refl, Iso.refl_trans,
    pasteSquare_adjustSquare, ← pasteSquare_stackSquare]
  rfl
end IndexedConeComposition

namespace IndexedConeComposition
open CategoryTheory Bicategory SquareKit IndexedDiagram IndexedCone IndexedConeMapping
open FiniteHigherCell
open scoped Pseudofunctor.StrongTrans
variable {B : Type} [Bicategory.{0,0} B]

theorem adjust_coherence {x y z w : B} {d p : x ⟶ y} {e q : z ⟶ w}
    {u u' : x ⟶ z} {v : y ⟶ w} (χ : d ⟶ p) (ψ : e ⟶ q)
    (a : d ≫ v ≅ u ≫ e) (b : p ≫ v ≅ u ≫ q) (l : u' ≅ u)
    (h : χ ▷ v ≫ b.hom = a.hom ≫ u ◁ ψ) :
    χ ▷ v ≫ (adjustSquare b l (Iso.refl v)).hom =
      (adjustSquare a l (Iso.refl v)).hom ≫ u' ◁ ψ := by
  simp only [adjustSquare, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.refl_hom, Iso.symm_hom, whiskerLeft_id, Category.id_comp, Category.assoc]
  rw [← Category.assoc, h, Category.assoc, whisker_exchange]

variable {I : Type} [PartialOrder I] {F : Diagram I} {P Q R : Cone F}

def comp (a : Arrow P Q) (b : Arrow Q R) : Arrow P R where
  toArrowCore := coreComp a.toArrowCore b.toArrowCore
  coherence hij hjk := by
    apply Iso.ext
    have h := stackSquare_coherence (P.pair hij hjk).hom (Q.pair hij hjk).hom
      (R.pair hij hjk).hom (direct a.toArrowCore hij hjk) (pasted a.toArrowCore hij hjk)
      (direct b.toArrowCore hij hjk) (pasted b.toArrowCore hij hjk)
      (coherence hij hjk a) (coherence hij hjk b)
    have h' := adjust_coherence (P.pair hij hjk).hom (R.pair hij hjk).hom _ _
      (((F.restriction hjk).comp (F.restriction hij)).mapComp (a.obj _) (b.obj _)) h
    erw [← direct_comp (hij := hij) (hjk := hjk) a.toArrowCore b.toArrowCore,
      ← pasted_comp (hij := hij) (hjk := hjk) a.toArrowCore b.toArrowCore] at h'
    exact congrArg Iso.hom ((coherence_iff hij hjk (coreComp a.toArrowCore b.toArrowCore)).mpr h')

end IndexedConeComposition

namespace IndexedConeBicategory
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram IndexedCone IndexedConeMapping
open IndexedConeIdentity IndexedConeComposition
open scoped Pseudofunctor.StrongTrans

variable {B : Type} [Bicategory.{0,0} B]
def chosenEquivalence {x y : B} (f : x ⟶ y) (hf : IsEquivalenceArrow f) : Bicategory.Equivalence x y :=
  let e := Classical.choose hf
  let he := Classical.choose_spec hf
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := f) (g := e.inv)
    (e.unit ≪≫ whiskerRightIso (eqToIso he) e.inv)
    (whiskerLeftIso e.inv (eqToIso he).symm ≪≫ e.counit)

variable {I : Type} [PartialOrder I] {F : Diagram I} {P Q R S : Cone F}

def edgeObj (P : Cone F) {i j : I} (h : i < j) :
    BicategoryIsoComma.Obj (F.restriction h) (Pseudofunctor.id (F.fiber i)) :=
  ⟨P.obj j, P.obj i, chosenEquivalence (P.edge h) (P.edge_isEquivalenceArrow h)⟩

def edgeArrow (a : Arrow P Q) {i j : I} (h : i < j) :
    BicategoryIsoComma.Arrow (edgeObj P h) (edgeObj Q h) :=
  ⟨a.obj j, a.obj i, (a.edge h).symm⟩

def edgeCell {a b : Arrow P Q} (m : Cell a b) {i j : I} (h : i < j) :
    BicategoryIsoComma.Cell (edgeArrow a h) (edgeArrow b h) :=
  ⟨m.obj j, m.obj i, (FiniteHigherCell.Edge.square_compat_iff (a.edge h) (b.edge h) _ _).mp (m.edge h).symm⟩

theorem comp_edge (a : Arrow P Q) (b : Arrow Q R) {i j : I} (h : i < j) :
    ((comp a b).edge h) = FiniteHigherCell.composeSquare
      (F.restriction h) (Pseudofunctor.id _) (a.edge h) (b.edge h) := by
  apply Iso.ext
  simp [comp, coreComp, FiniteHigherCell.adjustSquare, FiniteHigherCell.stackSquare,
    FiniteHigherCell.composeSquare]

def cellWhiskerLeft (a : Arrow P Q) {b c : Arrow Q R} (m : Cell b c) :
    Cell (comp a b) (comp a c) where
  obj i := a.obj i ◁ m.obj i
  edge h := by
    rw [comp_edge, comp_edge]
    exact (FiniteHigherCell.Edge.whisker_left (edgeArrow a h) (edgeCell m h)).symm

def cellWhiskerRight {a b : Arrow P Q} (m : Cell a b) (c : Arrow Q R) :
    Cell (comp a c) (comp b c) where
  obj i := m.obj i ▷ c.obj i
  edge h := by
    rw [comp_edge, comp_edge]
    exact (FiniteHigherCell.Edge.whisker_right (edgeCell m h) (edgeArrow c h)).symm

def cellIso {a b : Arrow P Q} (e : ∀ i, a.obj i ≅ b.obj i)
    (he : ∀ {i j : I} (h : i < j),
      P.edge h ◁ (e i).hom ≫ (b.edge h).hom =
        (a.edge h).hom ≫ (F.restriction h).map₂ (e j).hom ▷ Q.edge h) : a ≅ b where
  hom := ⟨fun i => (e i).hom, he⟩
  inv := {
    obj i := (e i).inv
    edge {i j} h := (FiniteHigherCell.Edge.inverse (f := edgeArrow a h) (g := edgeArrow b h)
      (e j) (e i) (he h).symm).symm }
  hom_inv_id := Cell.ext _ _ (fun i => (e i).hom_inv_id)
  inv_hom_id := Cell.ext _ _ (fun i => (e i).inv_hom_id)

def arrowLeftUnitor (a : Arrow P Q) : comp (identity P) a ≅ a :=
  cellIso (fun i => λ_ (a.obj i)) (fun h => by
    rw [comp_edge]
    exact (FiniteHigherCell.Edge.left_unitor (edgeArrow a h)).symm)

def arrowRightUnitor (a : Arrow P Q) : comp a (identity Q) ≅ a :=
  cellIso (fun i => ρ_ (a.obj i)) (fun h => by
    rw [comp_edge]
    exact (FiniteHigherCell.Edge.right_unitor (edgeArrow a h)).symm)

def arrowAssociator (a : Arrow P Q) (b : Arrow Q R) (c : Arrow R S) :
    comp (comp a b) c ≅ comp a (comp b c) :=
  cellIso (fun i => α_ (a.obj i) (b.obj i) (c.obj i)) (fun h => by
    simp only [comp_edge]
    exact (FiniteHigherCell.Edge.associator (edgeArrow a h) (edgeArrow b h) (edgeArrow c h)).symm)
end IndexedConeBicategory

namespace IndexedConeBicategory
open CategoryTheory Bicategory SquareKit IndexedDiagram IndexedCone IndexedConeMapping
open IndexedConeIdentity IndexedConeComposition
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] {F : Diagram I}

instance categoryStruct : CategoryStruct (Cone F) where
  Hom := Arrow
  id := identity
  comp := comp

instance bicategory : Bicategory (Cone F) where
  homCategory := homCategory
  whiskerLeft := cellWhiskerLeft
  whiskerRight := cellWhiskerRight
  associator := arrowAssociator
  leftUnitor := arrowLeftUnitor
  rightUnitor := arrowRightUnitor
  whiskerLeft_id _ _ := Cell.ext _ _ (fun _ => whiskerLeft_id _ _)
  whiskerLeft_comp := by intros; exact Cell.ext _ _ (fun _ => whiskerLeft_comp _ _ _)
  id_whiskerLeft _ := Cell.ext _ _ (fun _ => id_whiskerLeft _)
  comp_whiskerLeft := by intros; exact Cell.ext _ _ (fun _ => comp_whiskerLeft _ _ _)
  id_whiskerRight _ _ := Cell.ext _ _ (fun _ => id_whiskerRight _ _)
  comp_whiskerRight _ _ _ := Cell.ext _ _ (fun _ => comp_whiskerRight _ _ _)
  whiskerRight_id _ := Cell.ext _ _ (fun _ => whiskerRight_id _)
  whiskerRight_comp _ _ _ := Cell.ext _ _ (fun _ => whiskerRight_comp _ _ _)
  whisker_assoc := by intros; exact Cell.ext _ _ (fun _ => whisker_assoc _ _ _)
  whisker_exchange _ _ := Cell.ext _ _ (fun _ => whisker_exchange _ _)
  pentagon _ _ _ _ := Cell.ext _ _ (fun _ => pentagon _ _ _ _)
  triangle _ _ := Cell.ext _ _ (fun _ => triangle _ _)

def evaluate (i : I) : Pseudofunctor (Cone F) (F.fiber i) where
  obj P := P.obj i
  map a := a.obj i
  map₂ m := m.obj i
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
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

end IndexedConeBicategory

end SquareKit.FiniteOverlap
