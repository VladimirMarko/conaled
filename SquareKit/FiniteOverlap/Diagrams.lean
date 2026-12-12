import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import SquareKit.FiniteHigherMapping
import SquareKit.FiniteHigherUniversal
import SquareKit.Internal.PseudofunctorCoherence

/-! Normalized diagrams on a poset and their pentagon and cone data. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section
namespace SquareKit.FiniteOverlap

namespace IndexedPentagon
open CategoryTheory Bicategory SquareKit
open scoped Pseudofunctor.StrongTrans

/-- One four-arrow restriction chain, retaining actual comparison components.
The two routes below are compared at every object in the largest fiber. -/
structure Quad where
  A : Type
  B : Type
  C : Type
  D : Type
  E : Type
  [aBicat : Bicategory.{0,0} A]
  [bBicat : Bicategory.{0,0} B]
  [cBicat : Bicategory.{0,0} C]
  [dBicat : Bicategory.{0,0} D]
  [eBicat : Bicategory.{0,0} E]
  r01 : Pseudofunctor B A
  r12 : Pseudofunctor C B
  r23 : Pseudofunctor D C
  r34 : Pseudofunctor E D
  r02 : Pseudofunctor C A
  r13 : Pseudofunctor D B
  r24 : Pseudofunctor E C
  r03 : Pseudofunctor D A
  r14 : Pseudofunctor E B
  r04 : Pseudofunctor E A
  c012 : r12.comp r01 ⟶ r02
  c123 : r23.comp r12 ⟶ r13
  c234 : r34.comp r23 ⟶ r24
  c013 : r13.comp r01 ⟶ r03
  c023 : r23.comp r02 ⟶ r03
  c124 : r24.comp r12 ⟶ r14
  c134 : r34.comp r13 ⟶ r14
  c014 : r14.comp r01 ⟶ r04
  c024 : r24.comp r02 ⟶ r04
  c034 : r34.comp r03 ⟶ r04
  a0123 : ∀ x : D, c012.app (r23.obj x) ≫ c023.app x ≅ r01.map (c123.app x) ≫ c013.app x
  a0134 : ∀ x : E, c013.app (r34.obj x) ≫ c034.app x ≅ r01.map (c134.app x) ≫ c014.app x
  a0234 : ∀ x : E, c023.app (r34.obj x) ≫ c034.app x ≅ r02.map (c234.app x) ≫ c024.app x
  a1234 : ∀ x : E, c123.app (r34.obj x) ≫ c134.app x ≅ r12.map (c234.app x) ≫ c124.app x
  a0124 : ∀ x : E, c012.app (r24.obj x) ≫ c024.app x ≅ r01.map (c124.app x) ≫ c014.app x

attribute [instance] Quad.aBicat Quad.bBicat Quad.cBicat Quad.dBicat Quad.eBicat
namespace Quad
variable (d : Quad) (x : d.E)

def vertex0 := (d.c012.app (d.r23.obj (d.r34.obj x)) ≫ d.c023.app (d.r34.obj x)) ≫ d.c034.app x
def vertex1 := (d.r01.map (d.c123.app (d.r34.obj x)) ≫ d.c013.app (d.r34.obj x)) ≫ d.c034.app x
def vertex2 := d.r01.map (d.c123.app (d.r34.obj x)) ≫ (d.r01.map (d.c134.app x) ≫ d.c014.app x)
def vertex3 := d.r01.map (d.r12.map (d.c234.app x)) ≫ (d.r01.map (d.c124.app x) ≫ d.c014.app x)
def vertex4 := d.c012.app (d.r23.obj (d.r34.obj x)) ≫ (d.r02.map (d.c234.app x) ≫ d.c024.app x)

def edge01 : d.vertex0 x ≅ d.vertex1 x :=
  whiskerRightIso (d.a0123 (d.r34.obj x)) (d.c034.app x)

def edge12 : d.vertex1 x ≅ d.vertex2 x :=
  (α_ _ _ _) ≪≫ whiskerLeftIso (d.r01.map (d.c123.app (d.r34.obj x))) (d.a0134 x)

def mappedMiddle : d.r01.map (d.c123.app (d.r34.obj x)) ≫ d.r01.map (d.c134.app x) ≅
    d.r01.map (d.r12.map (d.c234.app x)) ≫ d.r01.map (d.c124.app x) :=
  (d.r01.mapComp (d.c123.app (d.r34.obj x)) (d.c134.app x)).symm ≪≫
    d.r01.map₂Iso (d.a1234 x) ≪≫ d.r01.mapComp (d.r12.map (d.c234.app x)) (d.c124.app x)

def edge23 : d.vertex2 x ≅ d.vertex3 x :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (d.mappedMiddle x) (d.c014.app x) ≪≫ (α_ _ _ _)

def edge04 : d.vertex0 x ≅ d.vertex4 x :=
  (α_ _ _ _) ≪≫ whiskerLeftIso (d.c012.app (d.r23.obj (d.r34.obj x))) (d.a0234 x)

def edge43 : d.vertex4 x ≅ d.vertex3 x :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (d.c012.naturality (d.c234.app x)).symm (d.c024.app x) ≪≫
    (α_ _ _ _) ≪≫ whiskerLeftIso (d.r01.map (d.r12.map (d.c234.app x))) (d.a0124 x)

def longRoute : d.vertex0 x ≅ d.vertex3 x := d.edge01 x ≪≫ d.edge12 x ≪≫ d.edge23 x
def shortRoute : d.vertex0 x ≅ d.vertex3 x := d.edge04 x ≪≫ d.edge43 x

def Coherent : Prop := ∀ x : d.E, d.longRoute x = d.shortRoute x

end Quad
end IndexedPentagon

namespace TripleComponent
open CategoryTheory Bicategory SquareKit
open SquareKit.PseudofunctorPostcomposition SquareKit.PseudofunctorComposition
open SquareKit.PseudofunctorMapping
open scoped Pseudofunctor.StrongTrans
variable {A B C D : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B]
    [Bicategory.{0,0} C] [Bicategory.{0,0} D]

variable (r01 : Pseudofunctor B A) (r12 : Pseudofunctor C B)
    (r23 : Pseudofunctor D C) (r02 : Pseudofunctor C A)
    (r13 : Pseudofunctor D B) (r03 : Pseudofunctor D A)
    (c012 : r12.comp r01 ⟶ r02) (c123 : r23.comp r12 ⟶ r13)
    (c023 : r23.comp r02 ⟶ r03) (c013 : r13.comp r01 ⟶ r03)

def left : (r23.comp r12).comp r01 ⟶ r03 :=
  eqToHom (comp_assoc r23 r12 r01) ≫ (preTrans r23 c012 ≫ c023)
def right : (r23.comp r12).comp r01 ⟶ r03 := postTrans r01 c123 ≫ c013

theorem left_app (x : D) : (left r01 r12 r23 r02 r03 c012 c023).app x =
    𝟙 _ ≫ (c012.app (r23.obj x) ≫ c023.app x) := by
  change (eqToHom (comp_assoc r23 r12 r01)).app x ≫ _ = _
  rw [FiniteHigherCell.eqToHom_app]
  rfl

def component (a : left r01 r12 r23 r02 r03 c012 c023 ≅
    right r01 r12 r23 r13 r03 c123 c013) (x : D) :
    c012.app (r23.obj x) ≫ c023.app x ≅ r01.map (c123.app x) ≫ c013.app x :=
  (λ_ _).symm ≪≫ (eqToIso (left_app r01 r12 r23 r02 r03 c012 c023 x)).symm ≪≫
    FiniteHigherCell.appIso a x
end TripleComponent

namespace NaturalQuad
open CategoryTheory Bicategory SquareKit
open scoped Pseudofunctor.StrongTrans
open TripleComponent
structure Data where
  A : Type
  B : Type
  C : Type
  D : Type
  E : Type
  [aBicat : Bicategory.{0,0} A]
  [bBicat : Bicategory.{0,0} B]
  [cBicat : Bicategory.{0,0} C]
  [dBicat : Bicategory.{0,0} D]
  [eBicat : Bicategory.{0,0} E]
  r01 : Pseudofunctor B A
  r12 : Pseudofunctor C B
  r23 : Pseudofunctor D C
  r34 : Pseudofunctor E D
  r02 : Pseudofunctor C A
  r13 : Pseudofunctor D B
  r24 : Pseudofunctor E C
  r03 : Pseudofunctor D A
  r14 : Pseudofunctor E B
  r04 : Pseudofunctor E A
  c012 : Bicategory.Equivalence (r12.comp r01) r02
  c123 : Bicategory.Equivalence (r23.comp r12) r13
  c234 : Bicategory.Equivalence (r34.comp r23) r24
  c013 : Bicategory.Equivalence (r13.comp r01) r03
  c023 : Bicategory.Equivalence (r23.comp r02) r03
  c124 : Bicategory.Equivalence (r24.comp r12) r14
  c134 : Bicategory.Equivalence (r34.comp r13) r14
  c014 : Bicategory.Equivalence (r14.comp r01) r04
  c024 : Bicategory.Equivalence (r24.comp r02) r04
  c034 : Bicategory.Equivalence (r34.comp r03) r04
  a0123 : left r01 r12 r23 r02 r03 c012.hom c023.hom ≅
    right r01 r12 r23 r13 r03 c123.hom c013.hom
  a0134 : left r01 r13 r34 r03 r04 c013.hom c034.hom ≅
    right r01 r13 r34 r14 r04 c134.hom c014.hom
  a0234 : left r02 r23 r34 r03 r04 c023.hom c034.hom ≅
    right r02 r23 r34 r24 r04 c234.hom c024.hom
  a1234 : left r12 r23 r34 r13 r14 c123.hom c134.hom ≅
    right r12 r23 r34 r24 r14 c234.hom c124.hom
  a0124 : left r01 r12 r24 r02 r04 c012.hom c024.hom ≅
    right r01 r12 r24 r14 r04 c124.hom c014.hom

attribute [instance] Data.aBicat Data.bBicat Data.cBicat Data.dBicat Data.eBicat

def Data.components (d : Data) : IndexedPentagon.Quad where
  A := d.A
  B := d.B
  C := d.C
  D := d.D
  E := d.E
  r01 := d.r01
  r12 := d.r12
  r23 := d.r23
  r34 := d.r34
  r02 := d.r02
  r13 := d.r13
  r24 := d.r24
  r03 := d.r03
  r14 := d.r14
  r04 := d.r04
  c012 := d.c012.hom
  c123 := d.c123.hom
  c234 := d.c234.hom
  c013 := d.c013.hom
  c023 := d.c023.hom
  c124 := d.c124.hom
  c134 := d.c134.hom
  c014 := d.c014.hom
  c024 := d.c024.hom
  c034 := d.c034.hom
  a0123 := component d.r01 d.r12 d.r23 d.r02 d.r13 d.r03 d.c012.hom d.c123.hom d.c023.hom d.c013.hom d.a0123
  a0134 := component d.r01 d.r13 d.r34 d.r03 d.r14 d.r04 d.c013.hom d.c134.hom d.c034.hom d.c014.hom d.a0134
  a0234 := component d.r02 d.r23 d.r34 d.r03 d.r24 d.r04 d.c023.hom d.c234.hom d.c034.hom d.c024.hom d.a0234
  a1234 := component d.r12 d.r23 d.r34 d.r13 d.r24 d.r14 d.c123.hom d.c234.hom d.c134.hom d.c124.hom d.a1234
  a0124 := component d.r01 d.r12 d.r24 d.r02 d.r14 d.r04 d.c012.hom d.c124.hom d.c024.hom d.c014.hom d.a0124

structure Coherent extends Data where
  pentagon : toData.components.Coherent
end NaturalQuad

namespace IndexedDiagram
open CategoryTheory Bicategory SquareKit
open scoped Pseudofunctor.StrongTrans
open TripleComponent
variable (I : Type) [PartialOrder I]
/-- Restriction along strict inequalities, with the two- and three-step comparisons.
The indices are ordered by inclusion, so restriction reverses the order. -/
structure Core where
  fiber : I → Type
  [fiberBicat : ∀ i, Bicategory.{0,0} (fiber i)]
  restriction {i j : I} : i < j → Pseudofunctor (fiber j) (fiber i)
  comparison {i j k : I} (hij : i < j) (hjk : j < k) :
    Bicategory.Equivalence ((restriction hjk).comp (restriction hij)) (restriction (lt_trans hij hjk))
  associativity {i j k l : I} (hij : i < j) (hjk : j < k) (hkl : k < l) :
    left (restriction hij) (restriction hjk) (restriction hkl)
      (restriction (lt_trans hij hjk)) (restriction (lt_trans (lt_trans hij hjk) hkl))
      (comparison hij hjk).hom (comparison (lt_trans hij hjk) hkl).hom ≅
    right (restriction hij) (restriction hjk) (restriction hkl)
      (restriction (lt_trans hjk hkl)) (restriction (lt_trans hij (lt_trans hjk hkl)))
      (comparison hjk hkl).hom (comparison hij (lt_trans hjk hkl)).hom
attribute [instance] Core.fiberBicat

def Core.chain (F : IndexedDiagram.Core I) {i j k l m : I}
    (hij : i < j) (hjk : j < k) (hkl : k < l) (hlm : l < m) : NaturalQuad.Data where
  A := F.fiber i
  B := F.fiber j
  C := F.fiber k
  D := F.fiber l
  E := F.fiber m
  r01 := F.restriction hij
  r12 := F.restriction hjk
  r23 := F.restriction hkl
  r34 := F.restriction hlm
  r02 := F.restriction (lt_trans hij hjk)
  r13 := F.restriction (lt_trans hjk hkl)
  r24 := F.restriction (lt_trans hkl hlm)
  r03 := F.restriction (lt_trans (lt_trans hij hjk) hkl)
  r14 := F.restriction (lt_trans (lt_trans hjk hkl) hlm)
  r04 := F.restriction (lt_trans (lt_trans (lt_trans hij hjk) hkl) hlm)
  c012 := F.comparison hij hjk
  c123 := F.comparison hjk hkl
  c234 := F.comparison hkl hlm
  c013 := F.comparison hij (lt_trans hjk hkl)
  c023 := F.comparison (lt_trans hij hjk) hkl
  c124 := F.comparison hjk (lt_trans hkl hlm)
  c134 := F.comparison (lt_trans hjk hkl) hlm
  c014 := F.comparison hij (lt_trans (lt_trans hjk hkl) hlm)
  c024 := F.comparison (lt_trans hij hjk) (lt_trans hkl hlm)
  c034 := F.comparison (lt_trans (lt_trans hij hjk) hkl) hlm
  a0123 := F.associativity hij hjk hkl
  a0134 := F.associativity hij (lt_trans hjk hkl) hlm
  a0234 := F.associativity (lt_trans hij hjk) hkl hlm
  a1234 := F.associativity hjk hkl hlm
  a0124 := F.associativity hij hjk (lt_trans hkl hlm)

/-- A normalized weak diagram. The two routes around each four-step pentagon
are compared as isomorphisms, pointwise in the largest fiber. -/
structure Diagram extends Core I where
  pentagon {i j k l m : I} (hij : i < j) (hjk : j < k) (hkl : k < l) (hlm : l < m) :
    (toCore.chain I hij hjk hkl hlm).components.Coherent
end IndexedDiagram

namespace IndexedCone
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] (F : IndexedDiagram.Core I)

structure Pair where
  obj (i : I) : F.fiber i
  edge {i j : I} (h : i < j) : (F.restriction h).obj (obj j) ⟶ obj i
  edge_isEquivalenceArrow {i j : I} (h : i < j) : IsEquivalenceArrow (edge h)
  pair {i j k : I} (hij : i < j) (hjk : j < k) :
    (F.comparison hij hjk).hom.app (obj k) ≫ edge (lt_trans hij hjk) ≅
      (F.restriction hij).map (edge hjk) ≫ edge hij

variable {F} (P : Pair F) {i j k l : I} (hij : i < j) (hjk : j < k) (hkl : k < l)

def source :=
  ((F.comparison hij hjk).hom.app ((F.restriction hkl).obj (P.obj l)) ≫
    (F.comparison (lt_trans hij hjk) hkl).hom.app (P.obj l)) ≫
    P.edge (lt_trans (lt_trans hij hjk) hkl)

def target := (F.restriction hij).map ((F.restriction hjk).map (P.edge hkl)) ≫
  ((F.restriction hij).map (P.edge hjk) ≫ P.edge hij)

def leftRoute : source P hij hjk hkl ≅ target P hij hjk hkl :=
  (α_ _ _ _) ≪≫ whiskerLeftIso _ (P.pair (lt_trans hij hjk) hkl) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso
      ((F.comparison hij hjk).hom.naturality (P.edge hkl)).symm _ ≪≫
    (α_ _ _ _) ≪≫ whiskerLeftIso _ (P.pair hij hjk)

def rightRoute : source P hij hjk hkl ≅ target P hij hjk hkl :=
  whiskerRightIso (TripleComponent.component _ _ _ _ _ _ _ _ _ _
    (F.associativity hij hjk hkl) (P.obj l)) _ ≪≫
  (α_ _ _ _) ≪≫ whiskerLeftIso _ (P.pair hij (lt_trans hjk hkl)) ≪≫
  (α_ _ _ _).symm ≪≫ whiskerRightIso (
    ((F.restriction hij).mapComp _ _).symm ≪≫
      (F.restriction hij).map₂Iso (P.pair hjk hkl) ≪≫
      (F.restriction hij).mapComp _ _) _ ≪≫ (α_ _ _ _)

/-- Descent data on the whole index poset. Edges are equivalences and the
pair isomorphisms must agree under the diagram associator. -/
structure Cone (F : Diagram I) extends Pair F.toCore where
  coherence {i j k l : I} (hij : i < j) (hjk : j < k) (hkl : k < l) :
    leftRoute toPair hij hjk hkl = rightRoute toPair hij hjk hkl

end IndexedCone

end SquareKit.FiniteOverlap
