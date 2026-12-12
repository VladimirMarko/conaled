import SquareKit.FiniteOverlap.Normalization

/-! The pentagon with a possibly repeated first vertex. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section
namespace SquareKit.FiniteOverlap

namespace NormalizedAssociator
open CategoryTheory Bicategory SquareKit IndexedDiagram
open ClosedRestriction NormalizedEdge
open scoped Pseudofunctor.StrongTrans
variable {A B C D : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B]
  [Bicategory.{0,0} C] [Bicategory.{0,0} D]

theorem transport_heq (r12 : Pseudofunctor C B) (r23 : Pseudofunctor D C) (r13 : Pseudofunctor D B)
    (c123 : r23.comp r12 ⟶ r13)
    {r01 r01' : Pseudofunctor B A} {r02 r02' : Pseudofunctor C A} {r03 r03' : Pseudofunctor D A}
    (e01 : r01 = r01') (e02 : r02 = r02') (e03 : r03 = r03')
    {c012 : r12.comp r01 ⟶ r02} {c023 : r23.comp r02 ⟶ r03} {c013 : r13.comp r01 ⟶ r03}
    {c012' : r12.comp r01' ⟶ r02'} {c023' : r23.comp r02' ⟶ r03'} {c013' : r13.comp r01' ⟶ r03'}
    (h012 : HEq c012 c012') (h023 : HEq c023 c023') (h013 : HEq c013 c013')
    (a : TripleComponent.left r01 r12 r23 r02 r03 c012 c023 ≅
      TripleComponent.right r01 r12 r23 r13 r03 c123 c013) : HEq (transport r12 r23 r13 c123 e01 e02 e03 h012 h023 h013 a) a := by
  cases e01; cases e02; cases e03
  cases h012; cases h023; cases h013
  rfl
variable {I : Type} [PartialOrder I] (F : Diagram I) {p i j k : I}
  (hp : p ≤ i) (h : i < j) (q : j < k)

theorem associativity_strict (hp' : p < i) :
    HEq (associativity F hp h q) (F.associativity hp' h q) := by
  classical
  dsimp only [associativity]
  rw [dite_eq_right (ne_of_lt hp')]
  exact transport_heq _ _ _ _ _ _ _ _ _ _ _

theorem associativity_same {i j k : I} (h : i < j) (q : j < k) :
    HEq (associativity F (le_refl i) h q)
      (LeftUnitAssociator.associativity (F.restriction h) (F.restriction q)
        (F.restriction (lt_trans h q)) (F.comparison h q).hom) := by
  classical
  dsimp only [associativity]
  rw [dite_eq_left rfl]
  exact transport_heq _ _ _ _ _ _ _ _ _ _ _

end NormalizedAssociator

namespace PentagonExtension
open CategoryTheory Bicategory SquareKit IndexedDiagram
open TripleComponent
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] (F : IndexedDiagram.Core I) {i j k l : I}
  (h : i < j) (q : j < k) (r : k < l) (A : Type) [Bicategory.{0,0} A]

structure Legs where
  r01 : Pseudofunctor (F.fiber i) A
  r02 : Pseudofunctor (F.fiber j) A
  r03 : Pseudofunctor (F.fiber k) A
  r04 : Pseudofunctor (F.fiber l) A
  c012 : (F.restriction h).comp r01 ⟶ r02
  c013 : (F.restriction (lt_trans h q)).comp r01 ⟶ r03
  c014 : (F.restriction (lt_trans h (lt_trans q r))).comp r01 ⟶ r04
  c023 : (F.restriction q).comp r02 ⟶ r03
  c024 : (F.restriction (lt_trans q r)).comp r02 ⟶ r04
  c034 : (F.restriction r).comp r03 ⟶ r04

structure Extension extends Legs F h q r A where
  a0123 : ∀ x : F.fiber k, c012.app ((F.restriction q).obj x) ≫ c023.app x ≅
    r01.map ((F.comparison h q).hom.app x) ≫ c013.app x
  a0134 : ∀ x : F.fiber l, c013.app ((F.restriction r).obj x) ≫ c034.app x ≅
    r01.map ((F.comparison (lt_trans h q) r).hom.app x) ≫ c014.app x
  a0234 : ∀ x : F.fiber l, c023.app ((F.restriction r).obj x) ≫ c034.app x ≅
    r02.map ((F.comparison q r).hom.app x) ≫ c024.app x
  a0124 : ∀ x : F.fiber l, c012.app ((F.restriction (lt_trans q r)).obj x) ≫ c024.app x ≅
    r01.map ((F.comparison h (lt_trans q r)).hom.app x) ≫ c014.app x

variable {F h q r A}
theorem Extension.ext {P Q : Extension F h q r A}
    (r01 : P.r01 = Q.r01) (r02 : P.r02 = Q.r02) (r03 : P.r03 = Q.r03) (r04 : P.r04 = Q.r04)
    (c012 : HEq P.c012 Q.c012) (c013 : HEq P.c013 Q.c013) (c014 : HEq P.c014 Q.c014)
    (c023 : HEq P.c023 Q.c023) (c024 : HEq P.c024 Q.c024) (c034 : HEq P.c034 Q.c034)
    (a0123 : HEq P.a0123 Q.a0123) (a0134 : HEq P.a0134 Q.a0134)
    (a0234 : HEq P.a0234 Q.a0234) (a0124 : HEq P.a0124 Q.a0124) : P = Q := by
  cases P with | mk P pa pb pc pd =>
    cases Q with | mk Q qa qb qc qd =>
      cases P; cases Q
      cases r01; cases r02; cases r03; cases r04
      cases c012; cases c013; cases c014; cases c023; cases c024; cases c034
      cases a0123; cases a0134; cases a0234; cases a0124
      rfl

def Extension.quad (P : Extension F h q r A) : IndexedPentagon.Quad where
  A := A
  B := F.fiber i
  C := F.fiber j
  D := F.fiber k
  E := F.fiber l
  r01 := P.r01
  r12 := F.restriction h
  r23 := F.restriction q
  r34 := F.restriction r
  r02 := P.r02
  r13 := F.restriction (lt_trans h q)
  r24 := F.restriction (lt_trans q r)
  r03 := P.r03
  r14 := F.restriction (lt_trans h (lt_trans q r))
  r04 := P.r04
  c012 := P.c012
  c123 := (F.comparison h q).hom
  c234 := (F.comparison q r).hom
  c013 := P.c013
  c023 := P.c023
  c124 := (F.comparison h (lt_trans q r)).hom
  c134 := (F.comparison (lt_trans h q) r).hom
  c014 := P.c014
  c024 := P.c024
  c034 := P.c034
  a0123 := P.a0123
  a0134 := P.a0134
  a0234 := P.a0234
  a1234 := component _ _ _ _ _ _ _ _ _ _ (F.associativity h q r)
  a0124 := P.a0124

end PentagonExtension

namespace NormalizedAssociator
open CategoryTheory Bicategory SquareKit IndexedDiagram
open ClosedRestriction NormalizedEdge
open scoped Pseudofunctor.StrongTrans
variable {A B C D : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B]
  [Bicategory.{0,0} C] [Bicategory.{0,0} D]

theorem transport_component_heq (r12 : Pseudofunctor C B) (r23 : Pseudofunctor D C) (r13 : Pseudofunctor D B)
    (c123 : r23.comp r12 ⟶ r13)
    {r01 r01' : Pseudofunctor B A} {r02 r02' : Pseudofunctor C A} {r03 r03' : Pseudofunctor D A}
    (e01 : r01 = r01') (e02 : r02 = r02') (e03 : r03 = r03')
    {c012 : r12.comp r01 ⟶ r02} {c023 : r23.comp r02 ⟶ r03} {c013 : r13.comp r01 ⟶ r03}
    {c012' : r12.comp r01' ⟶ r02'} {c023' : r23.comp r02' ⟶ r03'} {c013' : r13.comp r01' ⟶ r03'}
    (h012 : HEq c012 c012') (h023 : HEq c023 c023') (h013 : HEq c013 c013')
    (a : TripleComponent.left r01 r12 r23 r02 r03 c012 c023 ≅
      TripleComponent.right r01 r12 r23 r13 r03 c123 c013) : HEq
      (TripleComponent.component r01' r12 r23 r02' r13 r03' c012' c123 c023' c013'
        (transport r12 r23 r13 c123 e01 e02 e03 h012 h023 h013 a))
      (TripleComponent.component r01 r12 r23 r02 r13 r03 c012 c123 c023 c013 a) := by
  cases e01; cases e02; cases e03
  cases h012; cases h023; cases h013
  rfl
variable {I : Type} [PartialOrder I] (F : Diagram I) {p i j k : I}
  (hp : p ≤ i) (h : i < j) (q : j < k)

def normalizedComponent := TripleComponent.component _ _ _ _ _ _ _ _ _ _ (associativity F hp h q)

theorem component_strict (hp' : p < i) :
    HEq (normalizedComponent F hp h q)
      (TripleComponent.component _ _ _ _ _ _ _ _ _ _ (F.associativity hp' h q)) := by
  classical
  dsimp only [normalizedComponent, associativity]
  rw [dite_eq_right (ne_of_lt hp')]
  exact transport_component_heq _ _ _ _ _ _ _ _ _ _ _

theorem component_same {i j k : I} (h : i < j) (q : j < k) :
    HEq (normalizedComponent F (le_refl i) h q)
      (TripleComponent.component _ _ _ _ _ _ _ _ _ _
        (LeftUnitAssociator.associativity (F.restriction h) (F.restriction q)
          (F.restriction (lt_trans h q)) (F.comparison h q).hom)) := by
  classical
  dsimp only [normalizedComponent, associativity]
  rw [dite_eq_left rfl]
  exact transport_component_heq _ _ _ _ _ _ _ _ _ _ _

end NormalizedAssociator

namespace NormalizedPentagon
open CategoryTheory Bicategory SquareKit IndexedDiagram
open ClosedRestriction NormalizedEdge NormalizedAssociator PentagonExtension
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] (F : Diagram I) {p i j k l : I}
  (hp : p ≤ i) (h : i < j) (q : j < k) (r : k < l)

def extension : Extension F.toCore h q r (F.fiber p) where
  r01 := vertexPseudo F i p hp
  r02 := vertexPseudo F j p (le_trans hp h.le)
  r03 := vertexPseudo F k p (le_trans hp (lt_trans h q).le)
  r04 := vertexPseudo F l p (le_trans hp (lt_trans h (lt_trans q r)).le)
  c012 := (edge F hp h).hom
  c013 := (edge F hp (lt_trans h q)).hom
  c014 := (edge F hp (lt_trans h (lt_trans q r))).hom
  c023 := (edge F (le_trans hp h.le) q).hom
  c024 := (edge F (le_trans hp h.le) (lt_trans q r)).hom
  c034 := (edge F (le_trans hp (lt_trans h q).le) r).hom
  a0123 := normalizedComponent F hp h q
  a0134 := normalizedComponent F hp (lt_trans h q) r
  a0234 := normalizedComponent F (le_trans hp h.le) q r
  a0124 := normalizedComponent F hp h (lt_trans q r)

def strictExtension (hp' : p < i) : Extension F.toCore h q r (F.fiber p) where
  r01 := F.restriction hp'
  r02 := F.restriction (lt_trans hp' h)
  r03 := F.restriction (lt_trans hp' (lt_trans h q))
  r04 := F.restriction (lt_trans hp' (lt_trans h (lt_trans q r)))
  c012 := (F.comparison hp' h).hom
  c013 := (F.comparison hp' (lt_trans h q)).hom
  c014 := (F.comparison hp' (lt_trans h (lt_trans q r))).hom
  c023 := (F.comparison (lt_trans hp' h) q).hom
  c024 := (F.comparison (lt_trans hp' h) (lt_trans q r)).hom
  c034 := (F.comparison (lt_trans hp' (lt_trans h q)) r).hom
  a0123 := TripleComponent.component _ _ _ _ _ _ _ _ _ _ (F.associativity hp' h q)
  a0134 := TripleComponent.component _ _ _ _ _ _ _ _ _ _ (F.associativity hp' (lt_trans h q) r)
  a0234 := TripleComponent.component _ _ _ _ _ _ _ _ _ _ (F.associativity (lt_trans hp' h) q r)
  a0124 := TripleComponent.component _ _ _ _ _ _ _ _ _ _ (F.associativity hp' h (lt_trans q r))

theorem extension_strict (hp' : p < i) : extension F hp h q r = strictExtension F h q r hp' := by
  apply Extension.ext
  · exact vertexPseudo_lt F i p hp hp'
  · exact vertexPseudo_lt F j p _ (lt_trans hp' h)
  · exact vertexPseudo_lt F k p _ (lt_trans hp' (lt_trans h q))
  · exact vertexPseudo_lt F l p _ (lt_trans hp' (lt_trans h (lt_trans q r)))
  · exact edge_strict F hp h hp'
  · exact edge_strict F hp (lt_trans h q) hp'
  · exact edge_strict F hp (lt_trans h (lt_trans q r)) hp'
  · exact edge_strict F _ q (lt_trans hp' h)
  · exact edge_strict F _ (lt_trans q r) (lt_trans hp' h)
  · exact edge_strict F _ r (lt_trans hp' (lt_trans h q))
  · exact component_strict F hp h q hp'
  · exact component_strict F hp (lt_trans h q) r hp'
  · exact component_strict F _ q r (lt_trans hp' h)
  · exact component_strict F hp h (lt_trans q r) hp'

theorem strict_coherent (hp' : p < i) : (extension F hp h q r).quad.Coherent := by
  rw [extension_strict F hp h q r hp']
  exact F.pentagon hp' h q r

end NormalizedPentagon

namespace NormalizedPentagon
open CategoryTheory Bicategory SquareKit IndexedDiagram
open ClosedRestriction NormalizedEdge NormalizedAssociator PentagonExtension
open NormalizedRestrictionComparison
open scoped Pseudofunctor.StrongTrans

theorem leftUnit_component {B C D : Type} [Bicategory.{0,0} B] [Bicategory.{0,0} C] [Bicategory.{0,0} D]
    (R : Pseudofunctor C B) (S : Pseudofunctor D C) (T : Pseudofunctor D B)
    (c : S.comp R ⟶ T) (x : D) :
    TripleComponent.component _ _ _ _ _ _ _ _ _ _ (LeftUnitAssociator.associativity R S T c) x =
      (λ_ (c.app x)) ≪≫ (ρ_ (c.app x)).symm := by
  apply Iso.ext
  dsimp +instances [TripleComponent.component, LeftUnitAssociator.associativity,
    ConstantIndexedCone.prependEqIso, FiniteHigherCell.appIso, LeftUnitAssociator.normalized]
  simp [PseudofunctorMapping.preTrans]

variable {I : Type} [PartialOrder I] (F : Diagram I) {i j k l : I}
  (h : i < j) (q : j < k) (r : k < l)

def endpointExtension : Extension F.toCore h q r (F.fiber i) where
  r01 := Pseudofunctor.id _
  r02 := F.restriction h
  r03 := F.restriction (lt_trans h q)
  r04 := F.restriction (lt_trans h (lt_trans q r))
  c012 := (rightIdentityComparison (F.restriction h)).hom
  c013 := (rightIdentityComparison (F.restriction (lt_trans h q))).hom
  c014 := (rightIdentityComparison (F.restriction (lt_trans h (lt_trans q r)))).hom
  c023 := (F.comparison h q).hom
  c024 := (F.comparison h (lt_trans q r)).hom
  c034 := (F.comparison (lt_trans h q) r).hom
  a0123 := TripleComponent.component _ _ _ _ _ _ _ _ _ _
    (LeftUnitAssociator.associativity _ _ _ (F.comparison h q).hom)
  a0134 := TripleComponent.component _ _ _ _ _ _ _ _ _ _
    (LeftUnitAssociator.associativity _ _ _ (F.comparison (lt_trans h q) r).hom)
  a0234 := TripleComponent.component _ _ _ _ _ _ _ _ _ _ (F.associativity h q r)
  a0124 := TripleComponent.component _ _ _ _ _ _ _ _ _ _
    (LeftUnitAssociator.associativity _ _ _ (F.comparison h (lt_trans q r)).hom)

theorem extension_endpoint : extension F (le_refl i) h q r = endpointExtension F h q r := by
  apply Extension.ext
  · exact vertexPseudo_self F i
  · exact vertexPseudo_lt F j i h.le h
  · exact vertexPseudo_lt F k i _ (lt_trans h q)
  · exact vertexPseudo_lt F l i _ (lt_trans h (lt_trans q r))
  · exact edge_same F h
  · exact edge_same F (lt_trans h q)
  · exact edge_same F (lt_trans h (lt_trans q r))
  · exact edge_strict F _ q h
  · exact edge_strict F _ (lt_trans q r) h
  · exact edge_strict F _ r (lt_trans h q)
  · exact component_same F h q
  · exact component_same F (lt_trans h q) r
  · exact component_strict F _ q r h
  · exact component_same F h (lt_trans q r)

theorem endpoint_coherent : (endpointExtension F h q r).quad.Coherent := by
  intro x
  apply Iso.ext
  dsimp only [IndexedPentagon.Quad.longRoute, IndexedPentagon.Quad.shortRoute,
    IndexedPentagon.Quad.edge01, IndexedPentagon.Quad.edge12,
    IndexedPentagon.Quad.edge23, IndexedPentagon.Quad.edge04,
    IndexedPentagon.Quad.edge43, IndexedPentagon.Quad.mappedMiddle,
    endpointExtension, Extension.quad]
  simp only [leftUnit_component, LeftUnitAssociator.unit_app,
    LeftUnitAssociator.unit_naturality]
  dsimp +instances [Pseudofunctor.id]
  bicategory

theorem coherent {p : I} (hp : p ≤ i) : (extension F hp h q r).quad.Coherent := by
  by_cases e : p = i
  · subst p
    rw [extension_endpoint]
    exact endpoint_coherent F h q r
  · exact strict_coherent F hp h q r (lt_of_le_of_ne hp e)

end NormalizedPentagon

end SquareKit.FiniteOverlap
