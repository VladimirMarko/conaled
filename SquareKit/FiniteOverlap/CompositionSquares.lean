import SquareKit.FiniteOverlap.Pasting

/-! Expressing the three-arrow law in terms of pasted squares. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section
namespace SquareKit.FiniteOverlap

namespace IndexedSquare
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram
open IndexedMap IndexedMapTriple FiniteHigherCell SquareCoherence
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] {F S T : IndexedDiagram.Core I}
  (H : PairData F S) (K : PairData S T)
  {i j k l : I} (h : i < j) (q : j < k) (r : k < l) (x : F.fiber l)
def assoc (D : IndexedDiagram.Core I) {i j k l : I}
    (h : i < j) (q : j < k) (r : k < l) (y : D.fiber l) :=
  TripleComponent.component _ _ _ _ _ _ _ _ _ _ (D.associativity h q r) y

def pair (H : PairData F S) {i j k : I} (h : i < j) (q : j < k) (x : F.fiber k) :=
  chi H h q x ≪≫ (α_ _ _ _).symm

def first :=
  TripleSquare.first (chi H h q ((F.restriction r).obj x))
    ((S.comparison h q).hom.naturality ((H.edge r).hom.app x)).symm
    ((S.restriction h).mapComp ((H.edge q).hom.app ((F.restriction r).obj x))
      ((S.restriction q).map ((H.edge r).hom.app x)))

def second :=
  stackSquare ((H.edge h).hom.naturality ((F.comparison q r).hom.app x))
    (mapSquare (S.restriction h) (pair H q r x))

def left := route (H.obj i) (first H h q r x) (pair H (lt_trans h q) r x)
def right := route (H.obj i) (second H h q r x) (pair H h (lt_trans q r) x)

def path := (H.edge h).hom.app ((F.restriction q).obj ((F.restriction r).obj x)) ≫
  (S.restriction h).map ((H.edge q).hom.app ((F.restriction r).obj x) ≫
    (S.restriction q).map ((H.edge r).hom.app x))

def Coherent : Prop :=
  (H.obj i).map₂ (assoc F h q r x).hom ▷ (H.edge (lt_trans h (lt_trans q r))).hom.app x ≫
      (right H h q r x).hom =
    (left H h q r x).hom ≫ path H h q r x ◁ (assoc S h q r ((H.obj l).obj x)).hom
end IndexedSquare

namespace IndexedSquare
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram
open IndexedMap IndexedMapTriple FiniteHigherCell SquareCoherence
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] {F S T : IndexedDiagram.Core I}
  (H : PairData F S) (K : PairData S T)
  {i j k l : I} (h : i < j) (q : j < k) (r : k < l) (x : F.fiber l)
theorem compatible_iff : Compatible H h q r x ↔ Coherent H h q r x := by
  let J := (S.restriction h).mapComp ((H.edge q).hom.app ((F.restriction r).obj x))
      ((S.restriction q).map ((H.edge r).hom.app x))
  let U := TripleSquare.output
    (u := (H.edge h).hom.app ((F.restriction q).obj ((F.restriction r).obj x)))
    (o := (S.restriction h).map ((S.comparison q r).hom.app ((H.obj l).obj x)))
    (n := (S.comparison h (lt_trans q r)).hom.app ((H.obj l).obj x)) J
  have L : leftExpansion H h q r x ≪≫ targetComparison H h q r x =
      (pasteSquare (first H h q r x) (pair H (lt_trans h q) r x) ≪≫
        whiskerLeftIso _ (assoc S h q r ((H.obj l).obj x))) ≪≫ U := by
    rw [Iso.trans_assoc]
    exact (TripleSquare.left_eq (chi H h q ((F.restriction r).obj x))
      (chi H (lt_trans h q) r x)
      ((S.comparison h q).hom.naturality ((H.edge r).hom.app x)).symm J
      (assoc S h q r ((H.obj l).obj x))).symm
  have R : rightExpansion H h q r x =
      pasteSquare (second H h q r x) (pair H h (lt_trans q r) x) ≪≫ U := by
    unfold rightExpansion mappedPair
    rw [TripleSquare.mapped_pair]
    exact (TripleSquare.right_eq
      ((H.edge h).hom.naturality ((F.comparison q r).hom.app x))
      (chi H h (lt_trans q r) x) (mapSquare (S.restriction h) (pair H q r x)) J).symm
  unfold Compatible
  rw [L, R, ← Iso.trans_assoc (sourceComparison H h q r x)]
  have aux {A : Type} [Category A] {a b c : A} (m n : a ≅ b) (u : b ≅ c) :
      m ≪≫ u = n ≪≫ u ↔ m = n := by simp [Iso.ext_iff]
  rw [aux]
  exact routes_iff (H.obj i) (assoc F h q r x) (assoc S h q r ((H.obj l).obj x))
    (pasteSquare (first H h q r x) (pair H (lt_trans h q) r x))
    (pasteSquare (second H h q r x) (pair H h (lt_trans q r) x))
end IndexedSquare

namespace SquareCoherence
open CategoryTheory Bicategory SquareKit FiniteHigherCell
open scoped Pseudofunctor.StrongTrans
variable {B : Type} [Bicategory.{0,0} B]
  {a b c d e f : B}
  (u : a ⟶ b) {v : b ⟶ c} {w : c ⟶ d} {s : b ⟶ e} {t : e ⟶ d} (z : d ⟶ f)
  (N : v ≫ w ≅ s ≫ t)
def exchange : (u ≫ v) ≫ (w ≫ z) ≅ (u ≫ s) ≫ (t ≫ z) :=
  (α_ _ _ _) ≪≫ whiskerLeftIso u ((α_ _ _ _).symm ≪≫ whiskerRightIso N z ≪≫
    (α_ _ _ _)) ≪≫ (α_ _ _ _).symm

variable {l i j : B} {p : a ⟶ l} {q : l ⟶ i} {r : i ⟶ j}
  {m : c ⟶ i} {n : f ⟶ j}

  (A : p ≫ q ≅ u ≫ v ≫ m) (C : m ≫ r ≅ w ≫ z ≫ n)
  {X : a ⟶ c} {Y : e ⟶ f} (J : X ≅ u ≫ v) (L : Y ≅ t ≫ z)

def separate : X ≫ (w ≫ z) ≅ (u ≫ s) ≫ Y :=
  whiskerRightIso J _ ≪≫ exchange u z N ≪≫ whiskerLeftIso _ L.symm

theorem split_pair :
    stackSquare (A ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso J.symm _)
      (C ≪≫ (α_ _ _ _).symm) ≪≫ whiskerRightIso (separate u z N J L) n =
    ((α_ _ _ _).symm ≪≫ whiskerRightIso A _ ≪≫
      (α_ _ _ _) ≪≫ whiskerLeftIso _ ((α_ _ _ _) ≪≫
        whiskerLeftIso _ C ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso N _ ≪≫
        (α_ _ _ _)) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso L.symm _)) ≪≫ (α_ _ _ _).symm := by
  apply Iso.ext
  dsimp [stackSquare, separate, exchange]
  simp only [Category.assoc, comp_whiskerRight, whiskerLeft_comp]
  rw [associator_naturality_left_assoc, ← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
    whisker_exchange_assoc, ← comp_whiskerRight_assoc J.inv J.hom, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  bicategory
end SquareCoherence

namespace SquareCoherence
open CategoryTheory Bicategory SquareKit FiniteHigherCell
open scoped Pseudofunctor.StrongTrans
variable {B : Type} [Bicategory.{0,0} B]
  {a b c d e f : B}
  (u : a ⟶ b) {v : b ⟶ c} {w : c ⟶ d} {s : b ⟶ e} {t : e ⟶ d} (z : d ⟶ f)
  (N : v ≫ w ≅ s ≫ t)
variable {l i j : B} {p : a ⟶ l} {q : l ⟶ i} {r : i ⟶ j}
  {m : c ⟶ i} {n : f ⟶ j}

  (A : p ≫ q ≅ u ≫ v ≫ m) (C : m ≫ r ≅ w ≫ z ≫ n)
  {X : a ⟶ c} {Y : e ⟶ f} (J : X ≅ u ≫ v) (L : Y ≅ t ≫ z)

theorem correct {U : a ⟶ e} {V : e ⟶ f} {R : l ⟶ j}
    (a' : U ≅ u ≫ s) (b' : V ≅ Y) (c' : R ≅ q ≫ r)
    (P : p ≫ (q ≫ r) ≅ (u ≫ s) ≫ Y ≫ n)
    (Q : p ≫ (q ≫ r) ≅ (X ≫ (w ≫ z)) ≫ n)
    (M : X ≫ (w ≫ z) ≅ (u ≫ s) ≫ Y)
    (he : Q ≪≫ whiskerRightIso M n = P ≪≫ (α_ _ _ _).symm) :
    (whiskerLeftIso p c' ≪≫ P ≪≫ whiskerRightIso a'.symm _ ≪≫
      whiskerLeftIso _ (whiskerRightIso b'.symm n)) ≪≫ (α_ _ _ _).symm =
    adjustSquare Q
      (whiskerRightIso a' V ≪≫ whiskerLeftIso _ b' ≪≫ M.symm) c' := by
  apply Iso.ext
  have h := congrArg Iso.hom he
  dsimp at h
  dsimp [adjustSquare]
  simp only [Category.assoc, comp_whiskerRight]
  rw [← Category.assoc Q.hom, h, ← whisker_exchange_assoc]
  bicategory
end SquareCoherence

namespace IndexedSquare
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram
open IndexedMap IndexedMapTriple FiniteHigherCell SquareCoherence
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] {F S T : IndexedDiagram.Core I}
  (H : PairData F S) (K : PairData S T)
  {i j k l : I} (h : i < j) (q : j < k) (r : k < l)
variable (x : F.fiber k)
open IndexedMapComposition GlobalPairAssembly
set_option quotPrecheck false
local notation "HK" => (composePairs H K)
local notation "F₁" => ((F.restriction q).obj x)
local notation "U" => ((K.obj i).map ((H.edge h).hom.app F₁))
local notation "Z" => ((T.restriction h).map ((K.edge q).hom.app ((H.obj k).obj x)))
local notation "N" => ((K.edge h).hom.naturality ((H.edge q).hom.app x))
local notation "J" => ((K.obj i).mapComp ((H.edge h).hom.app F₁)
  ((S.restriction h).map ((H.edge q).hom.app x)))
local notation "L" => ((T.restriction h).mapComp ((K.obj j).map ((H.edge q).hom.app x))
  ((K.edge q).hom.app ((H.obj k).obj x)))

theorem split :
    liftSquare (K.obj i) (pair H h q x) (pair K h q ((H.obj k).obj x)) ≪≫
      whiskerRightIso (separate U Z N J L) _ =
    PairCompositionComponent.normalizedPair H K h q x ≪≫ (α_ _ _ _).symm := by
  unfold liftSquare pair
  have a := TripleSquare.mapped_pair (chi H h q x) (K.obj i)
  let R := mapSquare (K.obj i) (chi H h q x) ≪≫ whiskerLeftIso _ ((K.obj i).mapComp _ _)
  have b : mapSquare (K.obj i) (chi H h q x ≪≫ (α_ _ _ _).symm) =
      R ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (J).symm _ := by
    unfold R
    rw [a]
    apply Iso.ext
    simp
  rw [b]
  refine (split_pair U Z N R (chi K h q ((H.obj k).obj x)) J L).trans ?_
  apply Iso.ext
  dsimp [R, PairCompositionComponent.normalizedPair]
  simp only [comp_whiskerRight, Category.assoc]
end IndexedSquare

namespace IndexedSquare
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram
open IndexedMap IndexedMapTriple FiniteHigherCell SquareCoherence
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] {F S T : IndexedDiagram.Core I}
  (H : PairData F S) (K : PairData S T)
  {i j k l : I} (h : i < j) (q : j < k) (r : k < l)
variable (x : F.fiber k)
open IndexedMapComposition GlobalPairAssembly
set_option quotPrecheck false
local notation "HK" => (composePairs H K)
local notation "F₁" => ((F.restriction q).obj x)
local notation "U" => ((K.obj i).map ((H.edge h).hom.app F₁))
local notation "Z" => ((T.restriction h).map ((K.edge q).hom.app ((H.obj k).obj x)))
local notation "N" => ((K.edge h).hom.naturality ((H.edge q).hom.app x))
local notation "J" => ((K.obj i).mapComp ((H.edge h).hom.app F₁)
  ((S.restriction h).map ((H.edge q).hom.app x)))
local notation "L" => ((T.restriction h).mapComp ((K.obj j).map ((H.edge q).hom.app x))
  ((K.edge q).hom.app ((H.obj k).obj x)))
def joinPath (y : F.fiber j) {b : S.fiber j} {c : T.fiber j}
    (v : (H.obj j).obj y ⟶ b) (w : (K.obj j).obj b ⟶ c)
    {d : (K.obj j).obj ((H.obj j).obj y) ⟶ c}
    (a : d ≅ (K.obj j).map v ≫ w) :
    ((HK).edge h).hom.app y ≫ (T.restriction h).map d ≅
      (K.obj i).map ((H.edge h).hom.app y ≫ (S.restriction h).map v) ≫
        (K.edge h).hom.app b ≫ (T.restriction h).map w :=
  whiskerRightIso (composeApp H.toRawMap K.toRawMap h y) _ ≪≫
    whiskerLeftIso _ ((T.restriction h).map₂Iso a) ≪≫
      (separate _ _ ((K.edge h).hom.naturality v) ((K.obj i).mapComp _ _)
        ((T.restriction h).mapComp _ _)).symm

def joinPair := joinPath H K h F₁ ((H.edge q).hom.app x)
  ((K.edge q).hom.app ((H.obj k).obj x)) (composeApp H.toRawMap K.toRawMap q x)

theorem pair_comp :
    pair HK h q x =
      adjustSquare (liftSquare (K.obj i) (pair H h q x) (pair K h q ((H.obj k).obj x)))
        (joinPair H K h q x) (composeApp H.toRawMap K.toRawMap (lt_trans h q) x) := by
  unfold pair
  rw [GlobalPairResolvedResult.component]
  exact correct U Z (composeApp H.toRawMap K.toRawMap h F₁)
    ((T.restriction h).map₂Iso (composeApp H.toRawMap K.toRawMap q x))
    (composeApp H.toRawMap K.toRawMap (lt_trans h q) x) _ _ _ (split H K h q x)
end IndexedSquare

end SquareKit.FiniteOverlap
