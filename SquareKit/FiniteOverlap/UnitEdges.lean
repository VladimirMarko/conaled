import SquareKit.FiniteOverlap.Descent
import SquareKit.FiniteOverlap.Mapping
import SquareKit.FiniteOverlap.Normalization

/-! The completion and its restriction equivalences. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section
namespace SquareKit.FiniteOverlap

namespace IndexedCompletionUnit
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram IndexedCone
open ClosedRestriction IndexedProduct IndexedProductMapping
open scoped Pseudofunctor.StrongTrans
variable {α : Type} [DecidableEq α] (F : Diagram (Finset α))

/-- Complete by taking products of the original singleton fibers. Restrictions
select coordinates, including the empty family over the empty open. -/
def completion : Diagram (Finset α) := AtomicIndexedDiagram.diagram (fun p => F.fiber {p})

def obj (U : Finset α) : Pseudofunctor (F.fiber U) ((completion F).fiber U) :=
  AtomicCover.atomicRestriction U F

def pointComparison {V U : Finset α} (h : V < U) (p : V) :
    Bicategory.Equivalence ((F.restriction h).comp
      (vertexPseudo F V {p.val} (Finset.singleton_subset_iff.mpr p.property)))
      (vertexPseudo F U {p.val} (Finset.singleton_subset_iff.mpr (h.le p.property))) :=
  NormalizedEdge.edge F (Finset.singleton_subset_iff.mpr p.property) h

def edgeHom {V U : Finset α} (h : V < U) :
    (F.restriction h).comp (obj F V) ⟶ (obj F U).comp ((completion F).restriction h) :=
  ConstantIndexedCone.rebase
    (assembleTrans (fun p : V => F.fiber {p.val}) (fun p => (pointComparison F h p).hom))
    (comp_assemble _ (F.restriction h) _).symm
    (assemble_reindex (fun p : U => F.fiber {p.val})
      (fun p : V => (⟨p.val, h.le p.property⟩ : U))
      (fun p : U => vertexPseudo F U {p.val} (Finset.singleton_subset_iff.mpr p.property))).symm rfl rfl

def edge {V U : Finset α} (h : V < U) : Bicategory.Equivalence
    ((F.restriction h).comp (obj F V)) ((obj F U).comp ((completion F).restriction h)) :=
  PointwiseInverse.equivalence (edgeHom F h)
    (fun x => AtomicConeAssembly.productEquivalence
      (fun p => StrictRestrictionCone.appEquivalence (pointComparison F h p) x)) rfl

def raw : IndexedMap.RawMap F.toCore (completion F).toCore where
  obj := obj F
  edge := edge F

end IndexedCompletionUnit

end SquareKit.FiniteOverlap
