import SquareKit.FiniteOverlap.PointwiseInverse
import SquareKit.FiniteOverlap.Products

/-! Products indexed by points and the extraction and assembly of cones. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section
namespace SquareKit.FiniteOverlap

namespace AtomicIndexedDiagram
open CategoryTheory Bicategory SquareKit IndexedDiagram
open scoped Pseudofunctor.StrongTrans
variable {α : Type} (B : α → Type) [∀ p, Bicategory.{0,0} (B p)]
abbrev Fiber (U : Finset α) := ∀ p : U, B p.val

def restriction {U V : Finset α} (h : U < V) : Pseudofunctor (Fiber B V) (Fiber B U) :=
  (IndexedProduct.reindex (fun p : V => B p.val) (fun p : U => (⟨p.val, h.le p.property⟩ : V))).toPseudofunctor

theorem restriction_comp {U V W : Finset α} (h : U < V) (k : V < W) :
    (restriction B k).comp (restriction B h) = restriction B (lt_trans h k) := by
  apply PseudofunctorCoherence.ext
    (F := (restriction B k).comp (restriction B h)) (G := restriction B (lt_trans h k)) rfl
  · apply heq_of_eq
    funext x
    apply Iso.ext
    funext p
    exact Category.comp_id _
  · apply heq_of_eq
    funext x y z f g
    apply Iso.ext
    funext p
    exact Category.comp_id _

def comparison {U V W : Finset α} (h : U < V) (k : V < W) :
    Bicategory.Equivalence ((restriction B k).comp (restriction B h)) (restriction B (lt_trans h k)) :=
  PointwiseInverse.equivalence
    (PseudofunctorCoherence.retarget (𝟙 ((restriction B k).comp (restriction B h)))
      (restriction_comp B h k) rfl)
    (fun _ => Bicategory.Equivalence.id _) rfl

theorem comparison_app {U V W : Finset α} (h : U < V) (k : V < W) (x : Fiber B W) :
    (comparison B h k).hom.app x = 𝟙 ((restriction B (lt_trans h k)).obj x) := rfl

theorem comparison_naturality {U V W : Finset α} (h : U < V) (k : V < W)
    {x y : Fiber B W} (f : x ⟶ y) :
    (comparison B h k).hom.naturality f =
      (ρ_ ((restriction B (lt_trans h k)).map f)) ≪≫
        (λ_ ((restriction B (lt_trans h k)).map f)).symm := rfl

end AtomicIndexedDiagram

namespace AtomicIndexedDiagram
open CategoryTheory Bicategory SquareKit IndexedDiagram
open scoped Pseudofunctor.StrongTrans
variable {α : Type} (B : α → Type) [∀ p, Bicategory.{0,0} (B p)]
variable {U V W X : Finset α} (h : U < V) (k : V < W) (l : W < X)

def normalizedLeft :=
  ConstantIndexedCone.rebase
    (PseudofunctorMapping.preTrans (restriction B l) (comparison B h k).hom ≫
      (comparison B (lt_trans h k) l).hom)
    (PseudofunctorComposition.comp_assoc _ _ _).symm rfl rfl rfl

def normalizedAssociation : normalizedLeft B h k l ≅
    TripleComponent.right (restriction B h) (restriction B k) (restriction B l)
      (restriction B (lt_trans k l)) (restriction B (lt_trans h (lt_trans k l)))
      (comparison B k l).hom (comparison B h (lt_trans k l)).hom :=
  Pseudofunctor.StrongTrans.isoMk (fun x => Iso.refl
    (𝟙 ((restriction B (lt_trans h (lt_trans k l))).obj x) ≫ 𝟙 _)) (by
    intro x y f
    dsimp +instances [normalizedLeft, ConstantIndexedCone.rebase, TripleComponent.right,
      PseudofunctorMapping.preTrans, PseudofunctorPostcomposition.postTrans]
    simp only [comparison_naturality, comparison_app]
    funext p
    dsimp +instances [restriction, IndexedProduct.reindex, IndexedProduct.bicategory, IndexedProduct.categoryStruct]
    bicategory)

def association :
    TripleComponent.left (restriction B h) (restriction B k) (restriction B l)
      (restriction B (lt_trans h k)) (restriction B (lt_trans (lt_trans h k) l))
      (comparison B h k).hom (comparison B (lt_trans h k) l).hom ≅
    TripleComponent.right (restriction B h) (restriction B k) (restriction B l)
      (restriction B (lt_trans k l)) (restriction B (lt_trans h (lt_trans k l)))
      (comparison B k l).hom (comparison B h (lt_trans k l)).hom :=
  ConstantIndexedCone.prependEqIso (PseudofunctorComposition.comp_assoc _ _ _) rfl
    (PseudofunctorMapping.preTrans (restriction B l) (comparison B h k).hom ≫
      (comparison B (lt_trans h k) l).hom) ≪≫ normalizedAssociation B h k l

def core : IndexedDiagram.Core (Finset α) where
  fiber := Fiber B
  restriction := restriction B
  comparison := comparison B
  associativity := association B

theorem component_identity (x : Fiber B X) :
    TripleComponent.component _ _ _ _ _ _ _ _ _ _
      ((core B).associativity h k l) x =
        Iso.refl (𝟙 ((restriction B (lt_trans h (lt_trans k l))).obj x) ≫ 𝟙 _) := by
  apply Iso.ext
  dsimp +instances [core, association, TripleComponent.component, FiniteHigherCell.appIso,
    ConstantIndexedCone.prependEqIso, normalizedAssociation]
  simp [PseudofunctorMapping.preTrans]

def diagram : Diagram (Finset α) where
  toCore := core B
  pentagon {U V W X Y} h k l m := by
    intro x
    change Fiber B Y at x
    apply Iso.ext
    dsimp [Core.chain, NaturalQuad.Data.components,
      IndexedPentagon.Quad.longRoute, IndexedPentagon.Quad.shortRoute,
      IndexedPentagon.Quad.edge01, IndexedPentagon.Quad.edge12,
      IndexedPentagon.Quad.edge23, IndexedPentagon.Quad.edge04,
      IndexedPentagon.Quad.edge43, IndexedPentagon.Quad.mappedMiddle]
    simp only [component_identity]
    dsimp only [core]
    simp only [comparison_naturality, comparison_app]
    let z : Fiber B U := (restriction B (lt_trans h (lt_trans k (lt_trans l m)))).obj x
    let e : z ⟶ z := 𝟙 z
    change
      (𝟙 (e ≫ e) ▷ e) ≫ ((α_ e e e).hom ≫ e ◁ 𝟙 (e ≫ e)) ≫
        ((α_ e e e).inv ≫ ((𝟙 (e ≫ e) ≫ 𝟙 (e ≫ e) ≫ 𝟙 (e ≫ e)) ▷ e) ≫ (α_ e e e).hom) =
      ((α_ e e e).hom ≫ e ◁ 𝟙 (e ≫ e)) ≫
        ((α_ e e e).inv ≫ (((λ_ e).hom ≫ (ρ_ e).inv) ▷ e) ≫
          (α_ e e e).hom ≫ e ◁ 𝟙 (e ≫ e))
    bicategory

end AtomicIndexedDiagram

namespace IndexedConeReindex
open CategoryTheory Bicategory SquareKit IndexedDiagram IndexedCone
variable {I J : Type} [PartialOrder I] [PartialOrder J]
  (f : J → I) (hf : StrictMono f)

def core (F : IndexedDiagram.Core I) : IndexedDiagram.Core J where
  fiber j := F.fiber (f j)
  restriction h := F.restriction (hf h)
  comparison h k := F.comparison (hf h) (hf k)
  associativity h k l := F.associativity (hf h) (hf k) (hf l)

def diagram (F : Diagram I) : Diagram J where
  toCore := core f hf F.toCore
  pentagon h k l m := F.pentagon (hf h) (hf k) (hf l) (hf m)

def pairs {F : IndexedDiagram.Core I} (P : Pair F) : Pair (core f hf F) where
  obj j := P.obj (f j)
  edge h := P.edge (hf h)
  edge_isEquivalenceArrow h := P.edge_isEquivalenceArrow (hf h)
  pair h k := P.pair (hf h) (hf k)

def cone {F : Diagram I} (P : Cone F) : Cone (diagram f hf F) where
  toPair := pairs f hf P.toPair
  coherence h k l := P.coherence (hf h) (hf k) (hf l)
end IndexedConeReindex

namespace AtomicPointCone
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram IndexedCone
variable {α I : Type} [PartialOrder I] (B : α → Type) [∀ p, Bicategory.{0,0} (B p)]
  (f : I → Finset α) (hf : StrictMono f) (p : α) (hp : ∀ i, p ∈ f i)
  (P : Cone (IndexedConeReindex.diagram f hf (AtomicIndexedDiagram.diagram B)))

def pairs : Pair (ConstantIndexedCone.core (I := I) (B := B p)) where
  obj i := P.obj i ⟨p, hp i⟩
  edge {i j} h := P.edge h ⟨p, hp i⟩
  edge_isEquivalenceArrow {i j} h := by
    obtain ⟨e, he⟩ := P.edge_isEquivalenceArrow h
    exact ⟨Biequivalence.mapEquivalence
      (IndexedProduct.evaluation (fun q : f i => B q.val) ⟨p, hp i⟩).toPseudofunctor e,
      congrArg (fun z => z ⟨p, hp i⟩) he⟩
  pair {i j k} h k :=
    (IndexedProduct.evaluation (fun q : f i => B q.val) ⟨p, hp i⟩).toPseudofunctor.map₂Iso (P.pair h k)

def cone : Cone (ConstantIndexedCone.diagram (I := I) (B := B p)) where
  toPair := pairs B f hf p hp P
  coherence h k l := by
    apply Iso.ext
    have hc := congrArg (fun z => z.hom ⟨p, hp _⟩) (P.coherence h k l)
    dsimp only [leftRoute, rightRoute, IndexedConeReindex.diagram, IndexedConeReindex.core,
      AtomicIndexedDiagram.diagram] at hc
    simp only [AtomicIndexedDiagram.component_identity] at hc
    dsimp only [AtomicIndexedDiagram.core] at hc
    simp only [AtomicIndexedDiagram.comparison_naturality, AtomicIndexedDiagram.comparison_app] at hc
    dsimp only [leftRoute, rightRoute, pairs, ConstantIndexedCone.diagram]
    simp only [ConstantIndexedCone.component_identity]
    dsimp only [ConstantIndexedCone.core]
    simp only [ConstantIndexedCone.comparison_naturality, ConstantIndexedCone.comparison_app]
    dsimp +instances [AtomicIndexedDiagram.restriction, IndexedProduct.reindex,
      IndexedProduct.evaluation, IndexedProduct.bicategory, IndexedProduct.categoryStruct,
      whiskerLeftIso, whiskerRightIso] at hc ⊢
    exact hc

end AtomicPointCone

namespace AtomicConeAssembly
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram IndexedCone
variable {α I : Type} [PartialOrder I] (B : α → Type) [∀ p, Bicategory.{0,0} (B p)]
  (f : I → Finset α) (hf : StrictMono f)
abbrev PointIndex (p : α) := {i : I // p ∈ f i}
abbrev PointFamily := ∀ p : α, Cone (ConstantIndexedCone.diagram (I := PointIndex f p) (B := B p))

def extract (P : Cone (IndexedConeReindex.diagram f hf (AtomicIndexedDiagram.diagram B))) :
    PointFamily B f := fun p =>
  AtomicPointCone.cone B (fun i : PointIndex f p => f i.val)
    (fun _ _ h => hf h) p (fun i => i.property)
    (IndexedConeReindex.cone Subtype.val (fun _ _ h => h) P)

def productEquivalence {J : Type} {C : J → Type} [∀ j, Bicategory.{0,0} (C j)]
    {x y : ∀ j, C j} (e : ∀ j, Bicategory.Equivalence (x j) (y j)) :
    Bicategory.Equivalence x y where
  hom j := (e j).hom
  inv j := (e j).inv
  unit := Pi.isoMk (fun j => (e j).unit)
  counit := Pi.isoMk (fun j => (e j).counit)
  left_triangle := by
    apply Iso.ext
    funext j
    exact (e j).left_triangle_hom

variable (P : PointFamily B f)
def pairs : Pair (IndexedConeReindex.core f hf (AtomicIndexedDiagram.core B)) where
  obj i p := (P p.val).obj ⟨i, p.property⟩
  edge {i j} h p := (P p.val).edge (show (⟨i, p.property⟩ : PointIndex f p.val) <
    ⟨j, (hf h).le p.property⟩ from h)
  edge_isEquivalenceArrow {i j} h := by
    let es := fun p : f i => (P p.val).edge_isEquivalenceArrow
      (show (⟨i, p.property⟩ : PointIndex f p.val) < ⟨j, (hf h).le p.property⟩ from h)
    exact ⟨productEquivalence (fun p => (es p).choose), funext (fun p => (es p).choose_spec)⟩
  pair {i j k} h k₁ := Pi.isoMk (fun p : f i =>
    (P p.val).pair
      (show (⟨i, p.property⟩ : PointIndex f p.val) < ⟨j, (hf h).le p.property⟩ from h)
      (show (⟨j, (hf h).le p.property⟩ : PointIndex f p.val) <
        ⟨k, (hf (lt_trans h k₁)).le p.property⟩ from k₁))

def assemble : Cone (IndexedConeReindex.diagram f hf (AtomicIndexedDiagram.diagram B)) where
  toPair := pairs B f hf P
  coherence {i j k l} h k₁ l₁ := by
    apply Iso.ext
    funext p
    have hc := congrArg Iso.hom ((P p.val).coherence
      (show (⟨i, p.property⟩ : PointIndex f p.val) < ⟨j, (hf h).le p.property⟩ from h)
      (show (⟨j, (hf h).le p.property⟩ : PointIndex f p.val) <
        ⟨k, (hf (lt_trans h k₁)).le p.property⟩ from k₁)
      (show (⟨k, (hf (lt_trans h k₁)).le p.property⟩ : PointIndex f p.val) <
        ⟨l, (hf (lt_trans h (lt_trans k₁ l₁))).le p.property⟩ from l₁))
    dsimp only [leftRoute, rightRoute, ConstantIndexedCone.diagram] at hc
    simp only [ConstantIndexedCone.component_identity] at hc
    dsimp only [ConstantIndexedCone.core] at hc
    simp only [ConstantIndexedCone.comparison_naturality, ConstantIndexedCone.comparison_app] at hc
    dsimp only [leftRoute, rightRoute, pairs, IndexedConeReindex.diagram, IndexedConeReindex.core,
      AtomicIndexedDiagram.diagram]
    simp only [AtomicIndexedDiagram.component_identity]
    dsimp only [AtomicIndexedDiagram.core]
    simp only [AtomicIndexedDiagram.comparison_naturality, AtomicIndexedDiagram.comparison_app]
    dsimp +instances [AtomicIndexedDiagram.restriction, IndexedProduct.reindex,
      IndexedProduct.bicategory, IndexedProduct.categoryStruct, whiskerLeftIso, whiskerRightIso] at hc ⊢
    exact hc

end AtomicConeAssembly

end SquareKit.FiniteOverlap
