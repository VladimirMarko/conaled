import SquareKit.FiniteOverlap.RestrictionCells

/-! Normalizing comparisons and associators at repeated endpoints. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section
namespace SquareKit.FiniteOverlap

namespace LeftUnitAssociator
open CategoryTheory Bicategory SquareKit PseudofunctorMapping PseudofunctorPostcomposition PseudofunctorComposition
open NormalizedRestrictionComparison
open scoped Pseudofunctor.StrongTrans
variable {B C D : Type} [Bicategory.{0,0} B] [Bicategory.{0,0} C] [Bicategory.{0,0} D]
  (R : Pseudofunctor C B) (S : Pseudofunctor D C) (T : Pseudofunctor D B) (c : S.comp R ⟶ T)

theorem unit_app (R : Pseudofunctor C B) (x : C) :
    (rightIdentityComparison R).hom.app x = 𝟙 (R.obj x) := rfl

theorem unit_naturality (R : Pseudofunctor C B) {x y : C} (f : x ⟶ y) :
    (rightIdentityComparison R).hom.naturality f = (ρ_ (R.map f)) ≪≫ (λ_ (R.map f)).symm := rfl

def normalized : TripleNaturality.normalizedLeft (Pseudofunctor.id B) R S R T
    (rightIdentityComparison R).hom c ≅
    TripleComponent.right (Pseudofunctor.id B) R S T T c (rightIdentityComparison T).hom :=
  Pseudofunctor.StrongTrans.isoMk (fun x => (λ_ (c.app x)) ≪≫ (ρ_ (c.app x)).symm) (by
    intro x y f
    dsimp +instances [TripleNaturality.normalizedLeft, ConstantIndexedCone.rebase,
      TripleComponent.right, preTrans, postTrans]
    simp only [unit_app, unit_naturality]
    dsimp +instances
    simp [Pseudofunctor.id])

def associativity : TripleComponent.left (Pseudofunctor.id B) R S R T
    (rightIdentityComparison R).hom c ≅
    TripleComponent.right (Pseudofunctor.id B) R S T T c (rightIdentityComparison T).hom :=
  ConstantIndexedCone.prependEqIso (comp_assoc S R (Pseudofunctor.id B)) rfl
    (preTrans S (rightIdentityComparison R).hom ≫ c) ≪≫ normalized R S T c

end LeftUnitAssociator

namespace NormalizedEdge
open CategoryTheory Bicategory SquareKit IndexedDiagram
open ClosedRestriction ClosedRestrictionComputation
open NormalizedRestrictionComparison
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] (F : Diagram I) {v w u : I} (hv : v ≤ w) (hw : w < u)

def edge : Bicategory.Equivalence
    ((F.restriction hw).comp (vertexPseudo F w v hv)) (vertexPseudo F u v (le_trans hv hw.le)) := by
  simpa only [vertexPseudo_lt F u w hw.le hw] using
    NormalizedRestrictionComparison.comparison F u hw.le hv

theorem comparison_strict (hv' : v < w) :
    HEq (NormalizedRestrictionComparison.comparison F u hw.le hv).hom
      (F.comparison hv' hw).hom := by
  classical
  dsimp only [NormalizedRestrictionComparison.comparison]
  rw [dite_eq_right (ne_of_lt hv')]
  apply HEq.trans (cast_hom ?_ ?_ _ _) ?_
  · rw [vertexPseudo_lt F w v hv hv']
  · rfl
  · dsimp only [ClosedRestrictionComparison.comparison]
    rw [dite_eq_right (ne_of_lt hw)]
    apply cast_hom
    · rw [vertexPseudo_lt F u w hw.le hw]
    · rw [vertexPseudo_lt F u v _ (lt_trans hv' hw)]

theorem edge_strict (hv' : v < w) : HEq (edge F hv hw).hom (F.comparison hv' hw).hom := by
  apply HEq.trans ?_ (comparison_strict F hv hw hv')
  dsimp only [edge]
  apply cast_hom
  · rw [vertexPseudo_lt F u w hw.le hw]
  · rfl

theorem comparison_same {v u : I} (h : v < u) :
    HEq (NormalizedRestrictionComparison.comparison F u h.le (le_refl v)).hom
      (rightIdentityComparison (F.restriction h)).hom := by
  classical
  dsimp only [NormalizedRestrictionComparison.comparison]
  rw [dite_eq_left rfl]
  apply HEq.trans (cast_hom ?_ rfl _ _) ?_
  · rw [vertexPseudo_self]
  · rw [vertexPseudo_lt F u v h.le h]

theorem edge_same {v u : I} (h : v < u) :
    HEq (edge F (le_refl v) h).hom (rightIdentityComparison (F.restriction h)).hom := by
  apply HEq.trans ?_ (comparison_same F h)
  dsimp only [edge]
  apply cast_hom
  · rw [vertexPseudo_lt F u v h.le h]
  · rfl

end NormalizedEdge

namespace NormalizedAssociator
open CategoryTheory Bicategory SquareKit IndexedDiagram
open ClosedRestriction NormalizedEdge
open scoped Pseudofunctor.StrongTrans
variable {A B C D : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B]
  [Bicategory.{0,0} C] [Bicategory.{0,0} D]

def transport (r12 : Pseudofunctor C B) (r23 : Pseudofunctor D C) (r13 : Pseudofunctor D B)
    (c123 : r23.comp r12 ⟶ r13)
    {r01 r01' : Pseudofunctor B A} {r02 r02' : Pseudofunctor C A} {r03 r03' : Pseudofunctor D A}
    (e01 : r01 = r01') (e02 : r02 = r02') (e03 : r03 = r03')
    {c012 : r12.comp r01 ⟶ r02} {c023 : r23.comp r02 ⟶ r03} {c013 : r13.comp r01 ⟶ r03}
    {c012' : r12.comp r01' ⟶ r02'} {c023' : r23.comp r02' ⟶ r03'} {c013' : r13.comp r01' ⟶ r03'}
    (h012 : HEq c012 c012') (h023 : HEq c023 c023') (h013 : HEq c013 c013')
    (a : TripleComponent.left r01 r12 r23 r02 r03 c012 c023 ≅
      TripleComponent.right r01 r12 r23 r13 r03 c123 c013) :
    TripleComponent.left r01' r12 r23 r02' r03' c012' c023' ≅
      TripleComponent.right r01' r12 r23 r13 r03' c123 c013' := by
  cases e01; cases e02; cases e03
  cases h012; cases h023; cases h013
  exact a

variable {I : Type} [PartialOrder I] (F : Diagram I) {p i j k : I}
  (hp : p ≤ i) (h : i < j) (q : j < k)

def associativity :
    TripleComponent.left (vertexPseudo F i p hp) (F.restriction h) (F.restriction q)
      (vertexPseudo F j p (le_trans hp h.le)) (vertexPseudo F k p (le_trans hp (lt_trans h q).le))
      (edge F hp h).hom (edge F (le_trans hp h.le) q).hom ≅
    TripleComponent.right (vertexPseudo F i p hp) (F.restriction h) (F.restriction q)
      (F.restriction (lt_trans h q)) (vertexPseudo F k p (le_trans hp (lt_trans h q).le))
      (F.comparison h q).hom (edge F hp (lt_trans h q)).hom := by
  classical
  by_cases e : p = i
  · subst p
    exact transport _ _ _ (F.comparison h q).hom
      (vertexPseudo_self F i).symm (vertexPseudo_lt F j i h.le h).symm
      (vertexPseudo_lt F k i (lt_trans h q).le (lt_trans h q)).symm
      (edge_same F h).symm (edge_strict F h.le q h).symm (edge_same F (lt_trans h q)).symm
      (LeftUnitAssociator.associativity (F.restriction h) (F.restriction q)
        (F.restriction (lt_trans h q)) (F.comparison h q).hom)
  · have hp' := lt_of_le_of_ne hp e
    exact transport _ _ _ (F.comparison h q).hom
      (vertexPseudo_lt F i p hp hp').symm (vertexPseudo_lt F j p _ (lt_trans hp' h)).symm
      (vertexPseudo_lt F k p _ (lt_trans hp' (lt_trans h q))).symm
      (edge_strict F hp h hp').symm (edge_strict F (le_trans hp h.le) q (lt_trans hp' h)).symm
      (edge_strict F hp (lt_trans h q) hp').symm (F.associativity hp' h q)

end NormalizedAssociator

end SquareKit.FiniteOverlap
