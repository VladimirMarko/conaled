import SquareKit.FiniteOverlap.CompositionRoutes
import SquareKit.FiniteOverlap.ProductCoherence

/-! Composition of weak maps and reflection of the inverse coherence. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section
namespace SquareKit.FiniteOverlap

namespace DescentLocalInverse
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram
open IndexedMap IndexedMapComposition CounitBoundary
open scoped Pseudofunctor.StrongTrans
variable {α : Type} (T : Diagram (Finset α))
  (hT : IndexedCompletionUnit.Effective T)

def composite := rawCompose (raw T hT) (IndexedCompletionUnit.unit T).toRawMap

def square {V U : Finset α} (h : V < U) :
    ((composite T hT).edge h).hom ≫
      upper ((IndexedCompletionUnit.completion T).restriction h) (counit T hT U).hom ≅
    lower ((IndexedCompletionUnit.completion T).restriction h) (counit T hT V).hom := by
  letI := (hT V).2
  exact LocalInverseEdge.square _ _ _ _ (counit T hT V) (counit T hT U)
    (T.restriction h) ((IndexedCompletionUnit.completion T).restriction h)
    ((IndexedCompletionUnit.unit T).edge h)

def compositePair {V W U : Finset α} (h : V < W) (q : W < U) :=
  CounitPair.canonicalPair (composite T hT) (counit T hT) (square T hT) h q

def pairs : PairData (IndexedCompletionUnit.completion T).toCore T.toCore := by
  letI := fun V => (hT V).2
  exact PairCancellation.lift (raw T hT) (IndexedCompletionUnit.unit T).toPairData
    (compositePair T hT)

theorem recover {V W U : Finset α} (h : V < W) (q : W < U) :
    GlobalPairAssembly.globalPair (pairs T hT) (IndexedCompletionUnit.unit T).toPairData h q =
      compositePair T hT h q := by
  let := fun V => (hT V).2
  exact PairCancellation.recover (raw T hT) (IndexedCompletionUnit.unit T).toPairData
    h q (compositePair T hT)

end DescentLocalInverse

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

variable {l : Finset α} (r : k < l) (x : (AtomicIndexedDiagram.diagram B).fiber l)

theorem triple : Compatible (CounitPair.pairs H ε s) h q r x := by
  apply Iso.ext
  funext p
  rw [AtomicTriple.lhs_eq, AtomicTriple.rhs_eq]
  exact congrArg Iso.hom (AtomicTriple.coherent _ _ _ _ _ _
    (associative B H ε s h q r x p))
end AtomicCounit

namespace DescentLocalInverse
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram
open IndexedMap IndexedMapTriple IndexedMapComposition CounitBoundary
open scoped Pseudofunctor.StrongTrans
variable {α : Type} (T : Diagram (Finset α))
  (hT : IndexedCompletionUnit.Effective T)

theorem recover_all :
    GlobalPairAssembly.composePairs (pairs T hT) (IndexedCompletionUnit.unit T).toPairData =
      CounitPair.pairs (composite T hT) (counit T hT) (square T hT) := by
  apply congrArg (PairData.mk (composite T hT))
  funext i j k h q
  exact recover T hT h q

def recovered : IndexedMapTriple.Map (IndexedCompletionUnit.completion T)
    (IndexedCompletionUnit.completion T) where
  toPairData := GlobalPairAssembly.composePairs (pairs T hT) (IndexedCompletionUnit.unit T).toPairData
  triple h q r x := by
    rw [recover_all]
    exact AtomicCounit.triple (fun p => T.fiber {p}) (composite T hT)
      (counit T hT) (square T hT) h q r x

end DescentLocalInverse

namespace IndexedSquare
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram
open IndexedMap IndexedMapTriple FiniteHigherCell SquareCoherence
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] {F S T : IndexedDiagram.Core I}
  (H : PairData F S) (K : PairData S T)
  {i j k l : I} (h : i < j) (q : j < k) (r : k < l) (x : F.fiber l)
open IndexedMapComposition GlobalPairAssembly GlobalPair
set_option quotPrecheck false
local notation "HK" => (composePairs H K)

theorem composition_condition
    (k' : Compatible K h q r ((H.obj l).obj x)) :
    Compatible HK h q r x ↔
      (K.obj i).map₂ ((H.obj i).map₂ (assoc F h q r x).hom ▷
        (H.edge (lt_trans h (lt_trans q r))).hom.app x ≫ (right H h q r x).hom) =
      (K.obj i).map₂ ((left H h q r x).hom ≫ path H h q r x ◁
        (assoc S h q r ((H.obj l).obj x)).hom) := by
  rw [compatible_iff] at k' ⊢
  unfold Coherent at *
  rw [left_comp, right_comp]
  let E := StrictRestrictionCone.appEquivalence (K.edge (lt_trans h (lt_trans q r)))
    ((H.obj l).obj x)
  refine (adjust_iff _ _ _ _ (joinTriple H K h q r x) (composeApp H.toRawMap K.toRawMap
    (lt_trans h (lt_trans q r)) x)).trans ?_
  refine (stack_iff _ _ _ _ _ _ _ E rfl k').trans ?_
  exact mapped _ _ _ _ (K.obj i)

theorem composition (a : Compatible H h q r x)
    (b : Compatible K h q r ((H.obj l).obj x)) : Compatible HK h q r x :=
  (composition_condition H K h q r x b).mpr
    (congrArg (K.obj i).map₂ ((compatible_iff H h q r x).mp a))

theorem reflection [∀ a b, ((K.obj i).mapFunctor a b).Faithful]
    (b : Compatible K h q r ((H.obj l).obj x)) (e : Compatible HK h q r x) :
    Compatible H h q r x := by
  apply (compatible_iff H h q r x).mpr
  apply ((K.obj i).mapFunctor _ _).map_injective
  exact (composition_condition H K h q r x b).mp e

def compose {F S T : Diagram I} (a : IndexedMapTriple.Map F S)
    (b : IndexedMapTriple.Map S T) : IndexedMapTriple.Map F T where
  toPairData := composePairs a.toPairData b.toPairData
  triple h q r x := composition _ _ h q r x (a.triple h q r x) (b.triple h q r _)
end IndexedSquare

namespace DescentLocalInverse
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram
open IndexedMap IndexedMapTriple IndexedMapComposition CounitBoundary
open scoped Pseudofunctor.StrongTrans
variable {α : Type} (T : Diagram (Finset α))
  (hT : IndexedCompletionUnit.Effective T)

/-- Assemble the chosen local inverses. The triple law is reflected through
the locally faithful unit after identifying the recomposed pair data. -/
def inverseMap : IndexedMapTriple.Map (IndexedCompletionUnit.completion T) T where
  toPairData := pairs T hT
  triple {i j k l} h q r x := by
    let := (hT i).2
    exact IndexedSquare.reflection (pairs T hT) (IndexedCompletionUnit.unit T).toPairData
      h q r x ((IndexedCompletionUnit.unit T).triple h q r _) ((recovered T hT).triple h q r x)

end DescentLocalInverse

end SquareKit.FiniteOverlap
