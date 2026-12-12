import SquareKit.FiniteOverlap.Atomic

/-! Restricting cones and assembling pointwise transformations. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section
namespace SquareKit.FiniteOverlap

namespace StrictRestrictionCone
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram IndexedCone
open scoped Pseudofunctor.StrongTrans
variable {A B : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B]

def appEquivalence {F G : Pseudofunctor A B} (e : Bicategory.Equivalence F G) (x : A) :
    Bicategory.Equivalence (F.obj x) (G.obj x) :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := e.hom.app x) (g := e.inv.app x)
    (FiniteHigherCell.appIso e.unit x) (FiniteHigherCell.appIso e.counit x)

variable {I J : Type} [PartialOrder I] [PartialOrder J] (F : Diagram I)
  (u : I) (f : J → I) (hf : StrictMono f) (hu : ∀ j, f j < u) (x : F.fiber u)

def pairs : Pair (IndexedConeReindex.core f hf F.toCore) where
  obj j := (F.restriction (hu j)).obj x
  edge {_ j} h := (F.comparison (hf h) (hu j)).hom.app x
  edge_isEquivalenceArrow {_ j} h := ⟨appEquivalence (F.comparison (hf h) (hu j)) x, rfl⟩
  pair {_ _ k} h k₁ := TripleComponent.component _ _ _ _ _ _ _ _ _ _
    (F.associativity (hf h) (hf k₁) (hu k)) x

def cone : Cone (IndexedConeReindex.diagram f hf F) where
  toPair := pairs F u f hf hu x
  coherence {i j k l} h k₁ l₁ := by
    apply Iso.ext
    have q := congrArg Iso.hom (F.pentagon (hf h) (hf k₁) (hf l₁) (hu l) x)
    dsimp +instances [leftRoute, rightRoute, pairs, IndexedConeReindex.diagram, IndexedConeReindex.core,
      Core.chain, NaturalQuad.Data.components, IndexedPentagon.Quad.longRoute,
      IndexedPentagon.Quad.shortRoute, IndexedPentagon.Quad.edge01,
      IndexedPentagon.Quad.edge12, IndexedPentagon.Quad.edge23,
      IndexedPentagon.Quad.edge04, IndexedPentagon.Quad.edge43,
      IndexedPentagon.Quad.mappedMiddle] at q ⊢
    simpa only [Category.assoc] using q.symm

end StrictRestrictionCone

namespace IndexedProductMapping
open CategoryTheory Bicategory SquareKit IndexedProduct
open scoped Pseudofunctor.StrongTrans
variable {J A X : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} X]
  (B : J → Type) [∀ j, Bicategory.{0,0} (B j)]
  {F G : ∀ j, Pseudofunctor A (B j)}

def assembleTrans (a : ∀ j, F j ⟶ G j) : assemble B F ⟶ assemble B G where
  app x j := (a j).app x
  naturality f := Pi.isoMk (fun j => (a j).naturality f)
  naturality_naturality m := funext (fun j => (a j).naturality_naturality m)
  naturality_id x := funext (fun j => (a j).naturality_id x)
  naturality_comp f g := funext (fun j => (a j).naturality_comp f g)

def assembleEquivalence (e : ∀ j, Bicategory.Equivalence (F j) (G j)) :
    Bicategory.Equivalence (assemble B F) (assemble B G) :=
  PointwiseInverse.equivalence (assembleTrans B (fun j => (e j).hom))
    (fun x => AtomicConeAssembly.productEquivalence
      (fun j => StrictRestrictionCone.appEquivalence (e j) x)) rfl

theorem comp_assemble (R : Pseudofunctor X A) (F : ∀ j, Pseudofunctor A (B j)) :
    R.comp (assemble B F) = assemble B (fun j => R.comp (F j)) := by
  apply PseudofunctorCoherence.ext (F := R.comp (assemble B F))
    (G := assemble B (fun j => R.comp (F j))) rfl
  · apply heq_of_eq
    funext x
    apply Iso.ext
    funext j
    rfl
  · apply heq_of_eq
    funext x y z a b
    apply Iso.ext
    funext j
    rfl

theorem assemble_reindex {K : Type} (f : K → J) (F : ∀ j, Pseudofunctor A (B j)) :
    (assemble B F).comp (reindex B f).toPseudofunctor = assemble (fun k => B (f k)) (fun k => F (f k)) := by
  apply PseudofunctorCoherence.ext (F := (assemble B F).comp (reindex B f).toPseudofunctor)
    (G := assemble (fun k => B (f k)) (fun k => F (f k))) rfl
  · apply heq_of_eq
    funext x
    apply Iso.ext
    funext k
    change ((F (f k)).mapId x).hom ≫ 𝟙 _ = _
    exact Category.comp_id _
  · apply heq_of_eq
    funext x y z a b
    apply Iso.ext
    funext k
    change ((F (f k)).mapComp a b).hom ≫ 𝟙 _ = _
    exact Category.comp_id _

end IndexedProductMapping

end SquareKit.FiniteOverlap
