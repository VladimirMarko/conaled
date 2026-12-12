import SquareKit.FiniteOverlap.CounitComponents
import SquareKit.FiniteOverlap.FamilyPairs

/-! Three-arrow coherence in a product diagram. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section
namespace SquareKit.FiniteOverlap

namespace AtomicTriple
open CategoryTheory Bicategory SquareKit ContractedTriangle
variable {B : Type} [Bicategory.{0,0} B] {a b c d : B}
  {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d} {l : a ⟶ c} {m : b ⟶ d} {n : a ⟶ d}
  {i : a ⟶ a} {j : b ⟶ b} (e : i ≅ 𝟙 a) (t : j ≅ 𝟙 b)
  (A : i ≫ l ≅ f ≫ g ≫ 𝟙 c) (B' : j ≫ m ≅ g ≫ h ≫ 𝟙 d)
  (C : i ≫ n ≅ l ≫ h ≫ 𝟙 d) (D : i ≫ n ≅ f ≫ m ≫ 𝟙 d)

def stripUnit (e : i ≅ 𝟙 a) (n : a ⟶ d) := whiskerRightIso e n ≪≫ (λ_ n)

theorem factor : A = stripUnit e l ≪≫ normalize e A ≪≫ whiskerLeftIso f (ρ_ g).symm := by
  apply Iso.ext
  dsimp +instances [ContractedTriangle.normalize, stripUnit]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp, ← whiskerLeft_comp, whiskerLeft_id, Category.comp_id]

def commute (f : a ⟶ b) : i ≫ f ≅ f ≫ j :=
  stripUnit e f ≪≫ (ρ_ f).symm ≪≫ whiskerLeftIso f t.symm

def left : (i ≫ i) ≫ n ≅ f ≫ g ≫ h ≫ 𝟙 d ≫ 𝟙 d :=
  ((α_ _ _ _) ≪≫ whiskerLeftIso i C ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso A (h ≫ 𝟙 d)) ≪≫ UnitTripleStructure.targetPad f g h

def right : (i ≫ i) ≫ n ≅ f ≫ g ≫ h ≫ 𝟙 d ≫ 𝟙 d :=
  (α_ _ _ _) ≪≫ whiskerLeftIso i D ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (commute e t f) (m ≫ 𝟙 d) ≪≫ (α_ _ _ _) ≪≫
    whiskerLeftIso f ((α_ _ _ _).symm ≪≫ whiskerRightIso B' (𝟙 d) ≪≫
      (α_ _ _ _) ≪≫ whiskerLeftIso g (α_ _ _ _))

def start (e : i ≅ 𝟙 a) (n : a ⟶ d) :=
  (α_ i i n) ≪≫ whiskerLeftIso i (stripUnit e n) ≪≫ stripUnit e n

theorem left_eq : left A C =
    start e n ≪≫ normalize e C ≪≫ whiskerRightIso (normalize e A) h ≪≫
      (α_ f g h) ≪≫ PentagonRotation.unitPad f g h := by
  unfold left
  conv => lhs; rw [factor e A, factor e C]
  apply Iso.ext
  dsimp +instances [start, stripUnit, PentagonRotation.unitPad, UnitTripleStructure.targetPad]
  simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc, whisker_exchange_assoc]
  bicategory
theorem right_eq : right e t B' D =
    start e n ≪≫ normalize e D ≪≫ whiskerLeftIso f (normalize t B') ≪≫
      PentagonRotation.unitPad f g h := by
  unfold right commute
  conv => lhs; rw [factor t B', factor e D]
  apply Iso.ext
  dsimp +instances [start, stripUnit, PentagonRotation.unitPad]
  simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc, whisker_exchange_assoc]
  rw [associator_naturality_middle_assoc]
  simp only [← whiskerLeft_comp, associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  bicategory
end AtomicTriple

namespace AtomicTriple
open AtomicCounit
open CategoryTheory Bicategory SquareKit IndexedMap IndexedMapTriple
open CounitBoundary FiniteHigherCell IndexedProduct
open scoped Pseudofunctor.StrongTrans
variable {α : Type} (B : α → Type) [∀ p, Bicategory.{0,0} (B p)]
variable (D : α → Type) [∀ p, Bicategory.{0,0} (D p)]
variable (H : PairData (AtomicIndexedDiagram.diagram B).toCore (AtomicIndexedDiagram.diagram D).toCore)
  {i j k l : Finset α} (h : i < j) (q : j < k) (r : k < l) (x : (AtomicIndexedDiagram.diagram B).fiber l) (p : i)
theorem mapped :
    (mappedPair H h q r x).hom p =
      (chi H q r x).hom ⟨p.val, h.le p.property⟩ := by
  dsimp +instances [mappedPair, mapSquare, AtomicIndexedDiagram.diagram,
    AtomicIndexedDiagram.core, AtomicIndexedDiagram.restriction, reindex,
    IndexedProduct.bicategory, IndexedProduct.categoryStruct]
  simp only [whiskerLeft_id, Category.id_comp, Category.comp_id]

theorem assoc_id :
    TripleComponent.component _ _ _ _ _ _ _ _ _ _
      ((AtomicIndexedDiagram.diagram B).associativity h q r) x =
      Iso.refl (𝟙 (((AtomicIndexedDiagram.diagram B).restriction (lt_trans h (lt_trans q r))).obj x) ≫ 𝟙 _) :=
  AtomicIndexedDiagram.component_identity B h q r x

theorem refl_map {A D : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} D]
    (F : Pseudofunctor A D) (a : A) {b : D} (f : F.obj a ⟶ b) :
    (whiskerRightIso (mapSquare F (Iso.refl (𝟙 a ≫ 𝟙 a))) f).hom = 𝟙 _ := by
  dsimp +instances [mapSquare]
  simp only [F.map₂_id, Category.id_comp, Iso.inv_hom_id, id_whiskerRight]

theorem src :
    (sourceComparison H h q r x).hom = 𝟙 _ := by
  unfold sourceComparison
  rw [assoc_id]
  exact refl_map _ _ _

theorem tgt :
    (targetComparison H h q r x).hom p =
      (UnitTripleStructure.targetPad
        ((H.edge h).hom.app (((AtomicIndexedDiagram.diagram B).restriction q).obj (((AtomicIndexedDiagram.diagram B).restriction r).obj x)) p)
        ((H.edge q).hom.app (((AtomicIndexedDiagram.diagram B).restriction r).obj x) ⟨p.val, h.le p.property⟩)
        ((H.edge r).hom.app x ⟨p.val, q.le (h.le p.property)⟩)).hom := by
  unfold targetComparison
  rw [assoc_id]
  dsimp +instances [AtomicIndexedDiagram.diagram, AtomicIndexedDiagram.core]
  simp only [AtomicIndexedDiagram.comparison_app, AtomicIndexedDiagram.comparison_naturality]
  dsimp +instances [AtomicIndexedDiagram.restriction, reindex,
    IndexedProduct.bicategory, IndexedProduct.categoryStruct]
  exact congrArg Iso.hom (UnitTripleStructure.targetPad_formula _ _ _)
end AtomicTriple

namespace AtomicTriple
open AtomicCounit
open CategoryTheory Bicategory SquareKit IndexedMap IndexedMapTriple
open CounitBoundary FiniteHigherCell IndexedProduct
open scoped Pseudofunctor.StrongTrans
variable {α : Type} (B : α → Type) [∀ p, Bicategory.{0,0} (B p)]
variable (D : α → Type) [∀ p, Bicategory.{0,0} (D p)]
variable (H : PairData (AtomicIndexedDiagram.diagram B).toCore (AtomicIndexedDiagram.diagram D).toCore)
  {i j k l : Finset α} (h : i < j) (q : j < k) (r : k < l) (x : (AtomicIndexedDiagram.diagram B).fiber l) (p : i)
theorem edge_id (y : (AtomicIndexedDiagram.diagram B).fiber j) :
    ((H.edge h).hom.naturality (𝟙 y)).hom p =
      (commute (project D ((H.obj i).mapId (((AtomicIndexedDiagram.diagram B).restriction h).obj y)) p)
        (project D ((H.obj j).mapId y) ⟨p.val, h.le p.property⟩)
          ((H.edge h).hom.app y p)).hom := by
  have N := (H.edge h).hom.naturality_id y
  have N' := (Iso.eq_comp_inv (whiskerLeftIso _ (((H.obj j).comp ((AtomicIndexedDiagram.diagram D).restriction h)).mapId y))).mpr N
  rw [N']
  dsimp +instances [Pseudofunctor.comp, AtomicIndexedDiagram.diagram,
    AtomicIndexedDiagram.core, AtomicIndexedDiagram.restriction, reindex,
    IndexedProduct.bicategory, IndexedProduct.categoryStruct, commute, stripUnit, project]
  simp only [Category.id_comp, Category.assoc, (H.obj i).map₂_id]
  exact congrArg (fun z => z ▷ (H.edge h).hom.app y p ≫
    (λ_ _).hom ≫ (ρ_ _).inv ≫ (H.edge h).hom.app y p ◁ ((H.obj j).mapId y).inv ⟨p.val, h.le p.property⟩)
    (congrFun (Category.id_comp ((H.obj i).mapId (((AtomicIndexedDiagram.diagram B).restriction h).obj y)).hom) p)
end AtomicTriple

namespace AtomicTriple
open AtomicCounit
open CategoryTheory Bicategory SquareKit IndexedMap IndexedMapTriple
open CounitBoundary FiniteHigherCell IndexedProduct
open scoped Pseudofunctor.StrongTrans
variable {α : Type} (B : α → Type) [∀ p, Bicategory.{0,0} (B p)]
variable (D : α → Type) [∀ p, Bicategory.{0,0} (D p)]
variable (H : PairData (AtomicIndexedDiagram.diagram B).toCore (AtomicIndexedDiagram.diagram D).toCore)
  {i j k l : Finset α} (h : i < j) (q : j < k) (r : k < l) (x : (AtomicIndexedDiagram.diagram B).fiber l) (p : i)
set_option quotPrecheck false

local notation "e₀" => (project D ((H.obj i).mapId (((AtomicIndexedDiagram.diagram B).restriction (lt_trans h (lt_trans q r))).obj x)) p)
local notation "e₁" => (project D ((H.obj j).mapId (((AtomicIndexedDiagram.diagram B).restriction (lt_trans q r)).obj x)) ⟨p.val, h.le p.property⟩)
local notation "A₀" => (project D (chi H h q (((AtomicIndexedDiagram.diagram B).restriction r).obj x)) p)
local notation "A₁" => (project D (chi H q r x) ⟨p.val, h.le p.property⟩)
local notation "A₂" => (project D (chi H (lt_trans h q) r x) p)
local notation "A₃" => (project D (chi H h (lt_trans q r) x) p)

theorem lhs_eq :
    (leftExpansion H h q r x ≪≫ targetComparison H h q r x).hom p =
      (left A₀ A₂).hom := by
  change (leftExpansion H h q r x).hom p ≫ (targetComparison H h q r x).hom p = _
  rw [tgt]
  rfl

theorem rhs_eq :
    (sourceComparison H h q r x ≪≫ rightExpansion H h q r x).hom p =
      (right e₀ e₁ A₁ A₃).hom := by
  rw [Iso.trans_hom, src, Category.id_comp]
  dsimp +instances [rightExpansion, AtomicIndexedDiagram.diagram, AtomicIndexedDiagram.core,
    IndexedProduct.bicategory, IndexedProduct.categoryStruct]
  simp only [AtomicIndexedDiagram.comparison_app]
  simp only [mapped]
  let y := ((AtomicIndexedDiagram.diagram B).restriction (lt_trans q r)).obj x
  let f := (H.edge h).hom.app y p
  let m := (H.edge (lt_trans q r)).hom.app x ⟨p.val, h.le p.property⟩
  let g := (H.edge q).hom.app (((AtomicIndexedDiagram.diagram B).restriction r).obj x) ⟨p.val, h.le p.property⟩
  exact congrArg (fun z => (α_ _ _ _).hom ≫ _ ◁ (A₃).hom ≫ (α_ _ _ _).inv ≫
    z ▷ (m ≫ 𝟙 _) ≫ (α_ _ _ _).hom ≫ f ◁ ((α_ _ _ _).inv ≫ (A₁).hom ▷ 𝟙 _ ≫
      (α_ _ _ _).hom ≫ g ◁ (α_ _ _ _).hom)) (edge_id B D H h p y)
end AtomicTriple

namespace AtomicTriple
open CategoryTheory Bicategory SquareKit ContractedTriangle
variable {B : Type} [Bicategory.{0,0} B] {a b c d : B}
  {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d} {l : a ⟶ c} {m : b ⟶ d} {n : a ⟶ d}
  {i : a ⟶ a} {j : b ⟶ b} (e : i ≅ 𝟙 a) (t : j ≅ 𝟙 b)
  (A : i ≫ l ≅ f ≫ g ≫ 𝟙 c) (B' : j ≫ m ≅ g ≫ h ≫ 𝟙 d)
  (C : i ≫ n ≅ l ≫ h ≫ 𝟙 d) (D : i ≫ n ≅ f ≫ m ≫ 𝟙 d)
theorem coherent
    (w : normalize e C ≪≫ whiskerRightIso (normalize e A) h ≪≫ (α_ f g h) =
      normalize e D ≪≫ whiskerLeftIso f (normalize t B')) :
    left A C = right e t B' D := by
  rw [left_eq e, right_eq]
  simp only [← Iso.trans_assoc] at w
  rw [← Iso.trans_assoc (normalize e C), ← Iso.trans_assoc (_ ≪≫ _) (α_ f g h), w,
    Iso.trans_assoc]
end AtomicTriple

namespace AtomicFamily
open CategoryTheory Bicategory SquareKit IndexedMap IndexedMapTriple IndexedProduct
open AtomicIndexedDiagram FiniteHigherCell PseudofunctorMapping PseudofunctorPostcomposition
open scoped Pseudofunctor.StrongTrans
variable {α : Type} {B D : α → Type} [∀ p, Bicategory.{0,0} (B p)] [∀ p, Bicategory.{0,0} (D p)]
  (L : ∀ p, Pseudofunctor (B p) (D p)) {i j k l : Finset α} (h : i < j) (q : j < k) (r : k < l)

open AtomicCounit ContractedTriangle
theorem component (x : Fiber B k) :
    chi (pairs L) h q x = appIso (first L h q ≪≫ second L h q) x := by
  have e := GlobalPairResolvedClean.clean_component (pairs L) h q x
  change appIso ((pairs L).pair h q) x ≪≫ leftPastedAppIso (triangleMap (pairs L) h q) x = _
  rw [← e]
  exact IndexedCompletionUnit.appIso_cancel (first L h q) (second L h q)
    (GlobalPairClean.pastedNormalization (raw L) h q) x

theorem collapse {X : Type} [Bicategory.{0,0} X] {x : X} {a : x ⟶ x} (e : a ≅ 𝟙 x) :
    normalize e ((whiskerRightIso e (𝟙 x) ≪≫ (λ_ _)) ≪≫
      ((λ_ (𝟙 x)).symm ≪≫ whiskerLeftIso (𝟙 _) (ρ_ _).symm)) = (λ_ (𝟙 x)).symm := by
  apply Iso.ext
  dsimp +instances [ContractedTriangle.normalize]
  simp only [Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id,
    id_whiskerRight, Iso.hom_inv_id_assoc, ← whiskerLeft_comp,
    whiskerLeft_id, Category.comp_id]

theorem normalized (x : Fiber B k) (p : i) :
    normalize (project D (((pairs L).obj i).mapId (((diagram B).restriction (lt_trans h q)).obj x)) p)
      (project D (chi (pairs L) h q x) p) =
      (λ_ (𝟙 (((obj L i).obj ((restriction B (lt_trans h q)).obj x)) p))).symm := by
  rw [component]
  exact collapse _

theorem triple (x : Fiber B l) : Compatible (pairs L) h q r x := by
  apply Iso.ext
  funext p
  rw [AtomicTriple.lhs_eq, AtomicTriple.rhs_eq]
  apply congrArg Iso.hom
  apply AtomicTriple.coherent
  rw [normalized, normalized, normalized]
  erw [normalized L h q (((diagram B).restriction r).obj x) p]
  apply Iso.ext
  dsimp +instances
  bicategory

def family : IndexedMapTriple.Map (diagram B) (diagram D) where
  toPairData := pairs L
  triple := triple L
end AtomicFamily

end SquareKit.FiniteOverlap
