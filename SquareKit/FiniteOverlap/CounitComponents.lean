import SquareKit.FiniteOverlap.CompositionComponents
import SquareKit.FiniteOverlap.CounitPairs

/-! Computing the pasted counit and its contracted triangles. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section
namespace SquareKit.FiniteOverlap

namespace CounitPair
open CategoryTheory Bicategory SquareKit GlobalPair CounitBoundary
open PseudofunctorMapping PseudofunctorPostcomposition PseudofunctorComposition
open IndexedMap GlobalPairClean FiniteHigherMap
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] {F : IndexedDiagram.Core I}
  (H : RawMap F F) (ε : ∀ i, Bicategory.Equivalence (H.obj i) (Pseudofunctor.id _))
  (s : ∀ {i j : I} (h : i < j), (H.edge h).hom ≫ upper (F.restriction h) (ε j).hom ≅
    lower (F.restriction h) (ε i).hom)
  {i j k : I} (h : i < j) (q : j < k)

open FiniteHigherCell IndexedMapTriple GlobalPairEvaluation

def pairs : PairData F F where
  toRawMap := H
  pair := canonicalPair H ε s

def cleanPair : leftDirect (H.triangle h q) ≅ GlobalPairClean.pasted H h q :=
  PairCancellation.cancelRight _ (tail_hom H ε h q)
    (directRoute H ε s h q ≪≫ (pastedRoute H ε s h q).symm)

theorem clean (x : F.fiber k) :
    chi (pairs H ε s) h q x = appIso (cleanPair H ε s h q) x := by
  have n := GlobalPairResolvedClean.clean_component (pairs H ε s) h q x
  change appIso (cleanPair H ε s h q ≪≫ (pastedNormalization H h q).symm) x ≪≫
    leftPastedAppIso (triangleMap (pairs H ε s) h q) x = _
  rw [← n, appIso_trans, appIso_symm]
  change _ ≪≫ appIso (pastedNormalization H h q) x = _
  simp

theorem boundary :
    whiskerRightIso (cleanPair H ε s h q) (tail H ε h q) ≪≫ pastedRoute H ε s h q =
    directRoute H ε s h q := by
  unfold cleanPair
  rw [PairCancellation.cancelRight_spec]
  simp

theorem component (x : F.fiber k) :
    whiskerRightIso (chi (pairs H ε s) h q x) ((F.restriction (lt_trans h q)).map ((ε k).hom.app x)) ≪≫
      appIso (pastedRoute H ε s h q) x = appIso (directRoute H ε s h q) x := by
  rw [clean]
  exact congrArg (fun z => appIso z x) (boundary H ε s h q)

end CounitPair

namespace CounitPair
open CategoryTheory Bicategory SquareKit GlobalPair CounitBoundary
open PseudofunctorMapping PseudofunctorPostcomposition PseudofunctorComposition
open IndexedMap GlobalPairClean FiniteHigherMap
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] {F : IndexedDiagram.Core I}
  (H : RawMap F F) (ε : ∀ i, Bicategory.Equivalence (H.obj i) (Pseudofunctor.id _))
  (s : ∀ {i j : I} (h : i < j), (H.edge h).hom ≫ upper (F.restriction h) (ε j).hom ≅
    lower (F.restriction h) (ε i).hom)
  {i j k : I} (h : i < j) (q : j < k)

open FiniteHigherCell IndexedMapTriple GlobalPairEvaluation

def face (x : F.fiber k) :=
  appIso (s q) x

theorem first_component (x : F.fiber k) :
    appIso (firstSquare H ε s h q) x = appIso (s h) ((F.restriction q).obj x) := by
  apply Iso.ext
  rfl

theorem second_component (x : F.fiber k) :
    appIso (secondSquare H ε s h q) x =
      ((F.restriction h).mapComp ((H.edge q).hom.app x)
        ((F.restriction q).map ((ε k).hom.app x))).symm ≪≫
      (F.restriction h).map₂Iso (appIso (s q) x) := by
  apply Iso.ext
  dsimp +instances [secondSquare, appIso, postComp]
  simp
  rfl

theorem direct_component (x : F.fiber k) :
    appIso (directRoute H ε s h q) x =
      (α_ _ _ _) ≪≫ whiskerLeftIso _ (appIso (s (lt_trans h q)) x) ≪≫
        (ε i).hom.naturality ((F.comparison h q).hom.app x) := by
  apply Iso.ext
  dsimp +instances [directRoute, CounitBoundary.direct, appIso, Interchanger.exchange,
    rebaseIso, postTrans, preTrans]
  simp
  rfl

end CounitPair

namespace CounitPair
open CategoryTheory Bicategory SquareKit GlobalPair CounitBoundary
open PseudofunctorMapping PseudofunctorPostcomposition PseudofunctorComposition
open IndexedMap GlobalPairClean FiniteHigherMap
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] {F : IndexedDiagram.Core I}
  (H : RawMap F F) (ε : ∀ i, Bicategory.Equivalence (H.obj i) (Pseudofunctor.id _))
  (s : ∀ {i j : I} (h : i < j), (H.edge h).hom ≫ upper (F.restriction h) (ε j).hom ≅
    lower (F.restriction h) (ε i).hom)
  {i j k : I} (h : i < j) (q : j < k)

open FiniteHigherCell IndexedMapTriple GlobalPairEvaluation

theorem pasted_component (x : F.fiber k) :
    appIso (pastedRoute H ε s h q) x =
      (α_ _ _ _) ≪≫ whiskerLeftIso ((H.edge h).hom.app ((F.restriction q).obj x))
        ((α_ _ _ _) ≪≫ whiskerLeftIso ((F.restriction h).map ((H.edge q).hom.app x))
          ((F.comparison h q).hom.naturality ((ε k).hom.app x)).symm ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso
          (((F.restriction h).mapComp ((H.edge q).hom.app x)
            ((F.restriction q).map ((ε k).hom.app x))).symm ≪≫
            (F.restriction h).map₂Iso (appIso (s q) x)) _) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (appIso (s h) ((F.restriction q).obj x)) _ := by
  simp only [pastedRoute, appIso_trans, appIso_symm, appIso_whiskerLeft,
    appIso_whiskerRight, appIso_associator, first_component, second_component]
  rfl

end CounitPair

namespace ContractedTriangle
open CategoryTheory Bicategory SquareKit
variable {B : Type} [Bicategory.{0,0} B] {a b c d : B}
  {u : a ⟶ d} {v : b ⟶ d} {w : c ⟶ d}
  {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c}
  (p : f ≫ v ≅ u) (q : g ≫ w ≅ v) (r : h ≫ w ≅ u)

def collapse : (f ≫ g) ≫ w ≅ u :=
  (α_ _ _ _) ≪≫ whiskerLeftIso f q ≪≫ p

def Contracts (m : h ≅ f ≫ g) : Prop :=
  whiskerRightIso m w ≪≫ collapse p q = r

def normalize {i : a ⟶ a} (e : i ≅ 𝟙 a) (m : i ≫ h ≅ f ≫ g ≫ 𝟙 c) :
    h ≅ f ≫ g :=
  (λ_ h).symm ≪≫ whiskerRightIso e.symm h ≪≫ m ≪≫ whiskerLeftIso f (ρ_ g)

def pasted : (f ≫ g ≫ 𝟙 c) ≫ w ≅ u ≫ 𝟙 d :=
  (α_ _ _ _) ≪≫ whiskerLeftIso f ((α_ _ _ _) ≪≫
    whiskerLeftIso g ((λ_ w) ≪≫ (ρ_ w).symm) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso q (𝟙 d)) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso p (𝟙 d)

theorem contracts {i : a ⟶ a} (e : i ≅ 𝟙 a) (m : i ≫ h ≅ f ≫ g ≫ 𝟙 c)
    (law : whiskerRightIso m w ≪≫ pasted p q =
      (α_ _ _ _) ≪≫ whiskerLeftIso i r ≪≫ whiskerRightIso e u ≪≫ (λ_ u) ≪≫ (ρ_ u).symm) :
    Contracts p q r (normalize e m) := by
  have z := congrArg (fun t => (whiskerRightIso ((λ_ h).symm ≪≫ whiskerRightIso e.symm h) w ≪≫ t ≪≫ ρ_ u).hom) law
  unfold Contracts
  apply Iso.ext
  refine Eq.trans ?_ (z.trans ?_)
  · dsimp +instances [collapse, normalize, pasted]
    bicategory
  · dsimp +instances
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, comp_whiskerRight,
      associator_naturality_left_assoc]
    rw [← whisker_exchange_assoc]
    simp [← comp_whiskerRight_assoc]

end ContractedTriangle

namespace ContractedTriangle
open CategoryTheory Bicategory SquareKit
variable {B : Type} [Bicategory.{0,0} B] {a b c d z : B}
  {u : a ⟶ z} {v : b ⟶ z} {w : c ⟶ z} {t : d ⟶ z}
  {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d} {l : a ⟶ c} {m : b ⟶ d} {n : a ⟶ d}
  (p : f ≫ v ≅ u) (q : g ≫ w ≅ v) (r : h ≫ t ≅ w)
  (s : l ≫ w ≅ u) (j : m ≫ t ≅ v) (k : n ≫ t ≅ u)
  (A : l ≅ f ≫ g) (B' : m ≅ g ≫ h) (C : n ≅ l ≫ h) (D : n ≅ f ≫ m)

theorem expand_left (ha : Contracts p q s A) :
    whiskerRightIso (whiskerRightIso A h ≪≫ (α_ f g h)) t ≪≫ collapse p (collapse q r) =
      collapse s r := by
  unfold Contracts at ha
  rw [← ha]
  apply Iso.ext
  dsimp +instances [collapse]
  simp only [Category.assoc, comp_whiskerRight]
  rw [whisker_exchange_assoc]
  bicategory

theorem expand_right (hb : Contracts q r j B') :
    whiskerRightIso (whiskerLeftIso f B') t ≪≫ collapse p (collapse q r) =
      collapse p j := by
  unfold Contracts at hb
  rw [← hb]
  apply Iso.ext
  dsimp +instances [collapse]
  bicategory

theorem associative (ha : Contracts p q s A) (hb : Contracts q r j B')
    (hc : Contracts s r k C) (hd : Contracts p j k D)
    (ht : Bicategory.Equivalence d z) (et : ht.hom = t) :
    C ≪≫ whiskerRightIso A h ≪≫ (α_ f g h) = D ≪≫ whiskerLeftIso f B' := by
  subst t
  apply Iso.ext
  apply (HomWhiskering.right a ht.hom).map_injective
  apply (cancel_mono (collapse p (collapse q r)).hom).mp
  have e := expand_left p q r s A ha
  have e' := expand_right p q r j B' hb
  unfold Contracts at hc hd
  change (_ ≫ _) ▷ ht.hom ≫ _ = (_ ≫ _) ▷ ht.hom ≫ _
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc]
  exact congrArg Iso.hom ((congrArg (fun v => whiskerRightIso C ht.hom ≪≫ v) e).trans
    (hc.trans (hd.symm.trans (congrArg (fun v => whiskerRightIso D ht.hom ≪≫ v) e'.symm))))
end ContractedTriangle

namespace AtomicCounit
open CategoryTheory Bicategory SquareKit IndexedMap IndexedMapTriple
open CounitBoundary FiniteHigherCell IndexedProduct
open scoped Pseudofunctor.StrongTrans
variable {α : Type} (B : α → Type) [∀ p, Bicategory.{0,0} (B p)]
local notation "T" => (AtomicIndexedDiagram.diagram B)
variable (H : RawMap (AtomicIndexedDiagram.diagram B).toCore (AtomicIndexedDiagram.diagram B).toCore) (ε : ∀ i, Bicategory.Equivalence (H.obj i) (Pseudofunctor.id _))
  (s : ∀ {i j : Finset α} (h : i < j), (H.edge h).hom ≫ upper ((AtomicIndexedDiagram.diagram B).restriction h) (ε j).hom ≅
    lower ((AtomicIndexedDiagram.diagram B).restriction h) (ε i).hom)
  {i j k : Finset α} (h : i < j) (q : j < k)

def project {U : Finset α} {x y : AtomicIndexedDiagram.Fiber B U} {a b : x ⟶ y}
    (m : a ≅ b) (p : U) : a p ≅ b p where
  hom := m.hom p
  inv := m.inv p
  hom_inv_id := congrFun m.hom_inv_id p
  inv_hom_id := congrFun m.inv_hom_id p

def square (x : (AtomicIndexedDiagram.diagram B).fiber j) (p : i) := project B (appIso (s h) x) p

def triangle (x : (AtomicIndexedDiagram.diagram B).fiber k) (p : i) :=
  ContractedTriangle.normalize
    (project B ((H.obj i).mapId (((AtomicIndexedDiagram.diagram B).restriction (lt_trans h q)).obj x)) p)
    (project B (chi (CounitPair.pairs H ε s) h q x) p)

theorem direct (x : (AtomicIndexedDiagram.diagram B).fiber k) (p : i) :
    project B (appIso (CounitPair.directRoute H ε s h q) x) p =
      (α_ _ _ _) ≪≫ whiskerLeftIso _ (square B H ε s (lt_trans h q) x p) ≪≫
      whiskerRightIso (project B ((H.obj i).mapId
        (((AtomicIndexedDiagram.diagram B).restriction (lt_trans h q)).obj x)) p) _ ≪≫
      (λ_ _) ≪≫ (ρ_ _).symm := by
  rw [CounitPair.direct_component]
  apply Iso.ext
  have n := (ε i).hom.naturality_id (((AtomicIndexedDiagram.diagram B).restriction (lt_trans h q)).obj x)
  dsimp +instances [Pseudofunctor.id] at n
  simp only [whiskerLeft_id, Category.comp_id] at n
  exact congrArg (fun z => (α_ _ _ _).hom ≫ _ ◁ (square B H ε s (lt_trans h q) x p).hom ≫ z p) n
end AtomicCounit

namespace AtomicCounit
open CategoryTheory Bicategory SquareKit IndexedMap IndexedMapTriple
open CounitBoundary FiniteHigherCell IndexedProduct
open scoped Pseudofunctor.StrongTrans
variable {α : Type} (B : α → Type) [∀ p, Bicategory.{0,0} (B p)]
local notation "T" => (AtomicIndexedDiagram.diagram B)
variable (H : RawMap (AtomicIndexedDiagram.diagram B).toCore (AtomicIndexedDiagram.diagram B).toCore) (ε : ∀ i, Bicategory.Equivalence (H.obj i) (Pseudofunctor.id _))
  (s : ∀ {i j : Finset α} (h : i < j), (H.edge h).hom ≫ upper ((AtomicIndexedDiagram.diagram B).restriction h) (ε j).hom ≅
    lower ((AtomicIndexedDiagram.diagram B).restriction h) (ε i).hom)
  {i j k : Finset α} (h : i < j) (q : j < k)

theorem mapped (x : (AtomicIndexedDiagram.diagram B).fiber k) (p : i) :
    project B (((AtomicIndexedDiagram.diagram B).restriction h |>.mapComp
      ((H.edge q).hom.app x) (((AtomicIndexedDiagram.diagram B).restriction q).map
        ((ε k).hom.app x))).symm ≪≫
      ((AtomicIndexedDiagram.diagram B).restriction h).map₂Iso (appIso (s q) x)) p =
      square B H ε s q x ⟨p.val, h.le p.property⟩ := by
  apply Iso.ext
  exact Category.id_comp _

theorem pasted (x : (AtomicIndexedDiagram.diagram B).fiber k) (p : i) :
    project B (appIso (CounitPair.pastedRoute H ε s h q) x) p =
      ContractedTriangle.pasted
        (square B H ε s h (((AtomicIndexedDiagram.diagram B).restriction q).obj x) p)
        (square B H ε s q x ⟨p.val, h.le p.property⟩) := by
  rw [CounitPair.pasted_component, ← mapped B H ε s h q x p]
  apply Iso.ext
  rfl

theorem contracts (x : (AtomicIndexedDiagram.diagram B).fiber k) (p : i) :
    ContractedTriangle.Contracts
      (square B H ε s h (((AtomicIndexedDiagram.diagram B).restriction q).obj x) p)
      (square B H ε s q x ⟨p.val, h.le p.property⟩)
      (square B H ε s (lt_trans h q) x p) (triangle B H ε s h q x p) := by
  apply ContractedTriangle.contracts
  rw [← pasted B H ε s h q x p]
  refine Eq.trans ?_ (direct B H ε s h q x p)
  apply Iso.ext
  exact congrFun (congrArg Iso.hom (CounitPair.component H ε s h q x)) p

end AtomicCounit

namespace AtomicCounit
open CategoryTheory Bicategory SquareKit IndexedMap IndexedMapTriple
open CounitBoundary FiniteHigherCell IndexedProduct
open scoped Pseudofunctor.StrongTrans
variable {α : Type} (B : α → Type) [∀ p, Bicategory.{0,0} (B p)]
local notation "T" => (AtomicIndexedDiagram.diagram B)
variable (H : RawMap (AtomicIndexedDiagram.diagram B).toCore (AtomicIndexedDiagram.diagram B).toCore) (ε : ∀ i, Bicategory.Equivalence (H.obj i) (Pseudofunctor.id _))
  (s : ∀ {i j : Finset α} (h : i < j), (H.edge h).hom ≫ upper ((AtomicIndexedDiagram.diagram B).restriction h) (ε j).hom ≅
    lower ((AtomicIndexedDiagram.diagram B).restriction h) (ε i).hom)
  {i j k : Finset α} (h : i < j) (q : j < k)

variable {l : Finset α} (r : k < l)
theorem associative (x : (AtomicIndexedDiagram.diagram B).fiber l) (p : i) :
    triangle B H ε s (lt_trans h q) r x p ≪≫
      whiskerRightIso (triangle B H ε s h q (((AtomicIndexedDiagram.diagram B).restriction r).obj x) p)
        ((H.edge r).hom.app x ⟨p.val, q.le (h.le p.property)⟩) ≪≫ (α_ _ _ _) =
    triangle B H ε s h (lt_trans q r) x p ≪≫
      whiskerLeftIso ((H.edge h).hom.app (((AtomicIndexedDiagram.diagram B).restriction q).obj
        (((AtomicIndexedDiagram.diagram B).restriction r).obj x)) p)
        (triangle B H ε s q r x ⟨p.val, h.le p.property⟩) := by
  let E := Biequivalence.mapEquivalence
    (IndexedProduct.evaluation (fun u : l => B u.val)
      ⟨p.val, r.le (q.le (h.le p.property))⟩).toPseudofunctor
    (StrictRestrictionCone.appEquivalence (ε l) x)
  exact ContractedTriangle.associative _ _ _ _ _ _ _ _ _ _
    (contracts B H ε s h q (((AtomicIndexedDiagram.diagram B).restriction r).obj x) p)
    (contracts B H ε s q r x ⟨p.val, h.le p.property⟩)
    (contracts B H ε s (lt_trans h q) r x p)
    (contracts B H ε s h (lt_trans q r) x p) E rfl
end AtomicCounit

end SquareKit.FiniteOverlap
