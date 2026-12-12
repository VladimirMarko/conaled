import SquareKit.FiniteOverlap.Restriction

/-! Closed intervals and the unit cases of the cone pair equation. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section
namespace SquareKit.FiniteOverlap

namespace ClosedRestriction
open CategoryTheory Bicategory SquareKit IndexedDiagram
variable {I : Type} [PartialOrder I] (F : Diagram I) (u v : I) (hv : v ≤ u)

def vertexPseudo : Pseudofunctor (F.fiber u) (F.fiber v) := by
  classical
  by_cases h : v = u
  · subst v; exact Pseudofunctor.id _
  · exact F.restriction (lt_of_le_of_ne hv h)

theorem vertexPseudo_self : vertexPseudo F u u le_rfl = Pseudofunctor.id _ := by
  simp [vertexPseudo]

theorem vertexPseudo_lt (h : v < u) : vertexPseudo F u v hv = F.restriction h := by
  simp [vertexPseudo, ne_of_lt h]
end ClosedRestriction

namespace ClosedRestriction
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram IndexedCone
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] (F : Diagram I) (u : I) (x : F.fiber u)

def vertex (v : I) (hv : v ≤ u) : F.fiber v := (vertexPseudo F u v hv).obj x

theorem vertex_self (hv : u ≤ u) : vertex F u x u hv = x := by simp [vertex, vertexPseudo]
theorem vertex_lt {v : I} (hv : v ≤ u) (h : v < u) :
    vertex F u x v hv = (F.restriction h).obj x := by simp [vertex, vertexPseudo, ne_of_lt h]

def edgeEquivalence {v w : I} (hw : w ≤ u) (h : v < w) :
    Bicategory.Equivalence ((F.restriction h).obj (vertex F u x w hw))
      (vertex F u x v (le_trans h.le hw)) := by
  classical
  by_cases e : w = u
  · subst w
    simpa only [vertex_self, vertex_lt F u x _ h] using
      (Bicategory.Equivalence.id ((F.restriction h).obj x))
  · have hw' := lt_of_le_of_ne hw e
    have hv' := lt_trans h hw'
    simpa only [vertex_lt F u x _ hw', vertex_lt F u x _ hv', Pseudofunctor.comp,
      PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp_obj] using
      StrictRestrictionCone.appEquivalence (F.comparison h hw') x

def edge {v w : I} (hw : w ≤ u) (h : v < w) := (edgeEquivalence F u x hw h).hom

theorem edge_equivalence {v w : I} (hw : w ≤ u) (h : v < w) :
    IsEquivalenceArrow (edge F u x hw h) := ⟨edgeEquivalence F u x hw h, rfl⟩

end ClosedRestriction

namespace ClosedRestrictionComputation
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram IndexedCone
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] (F : Diagram I) (u : I) (x : F.fiber u)

open ClosedRestriction

theorem cast_hom {B : Type} [Bicategory.{0,0} B] {a b a' b' : B}
    (ha : a = a') (hb : b = b') (e : Bicategory.Equivalence a b)
    (h : Bicategory.Equivalence a b = Bicategory.Equivalence a' b') :
    HEq (cast h e).hom e.hom := by
  cases ha
  cases hb
  rfl

theorem edge_lt {v w : I} (hw : w ≤ u) (h : v < w) (hw' : w < u) :
    HEq (edge F u x hw h) ((F.comparison h hw').hom.app x) := by
  classical
  simp only [edge, edgeEquivalence, dite_eq_right (ne_of_lt hw')]
  apply cast_hom
  · simp [vertex, vertexPseudo, ne_of_lt hw', Pseudofunctor.comp]
  · simp [vertex, vertexPseudo, ne_of_lt (lt_trans h hw')]

theorem edge_top {v : I} (h : v < u) :
    HEq (edge F u x le_rfl h) (𝟙 ((F.restriction h).obj x)) := by
  classical
  simp only [edge, edgeEquivalence, dite_eq_left]
  apply cast_hom
  · simp [vertex, vertexPseudo]
  · simp [vertex, vertexPseudo, ne_of_lt h]

end ClosedRestrictionComputation

namespace ClosedRestrictionPair
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram IndexedCone
open ClosedRestriction ClosedRestrictionComputation
open scoped Pseudofunctor.StrongTrans
variable {A B C : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B] [Bicategory.{0,0} C]

def transportPair (R : Pseudofunctor B A) (S : Pseudofunctor C B) (T : Pseudofunctor C A)
    (c : S.comp R ⟶ T) {a a' : A} {b b' : B} {d d' : C}
    (ea : a = a') (eb : b = b') (ed : d = d')
    {p : R.obj b ⟶ a} {q : S.obj d ⟶ b} {r : T.obj d ⟶ a}
    {p' : R.obj b' ⟶ a'} {q' : S.obj d' ⟶ b'} {r' : T.obj d' ⟶ a'}
    (ep : HEq p p') (eq : HEq q q') (er : HEq r r')
    (χ : c.app d ≫ r ≅ R.map q ≫ p) : c.app d' ≫ r' ≅ R.map q' ≫ p' := by
  cases ea; cases eb; cases ed
  cases ep; cases eq; cases er
  exact χ

variable {I : Type} [PartialOrder I] (F : Diagram I) (u : I) (x : F.fiber u)

def pair {v w t : I} (ht : t ≤ u) (h : v < w) (k : w < t) :
    (F.comparison h k).hom.app (vertex F u x t ht) ≫ edge F u x ht (lt_trans h k) ≅
      (F.restriction h).map (edge F u x ht k) ≫ edge F u x (le_trans k.le ht) h := by
  classical
  by_cases e : t = u
  · subst t
    exact transportPair _ _ _ (F.comparison h k).hom
      (vertex_lt F u x _ (lt_trans h k)).symm (vertex_lt F u x _ k).symm
      (vertex_self F u x ht).symm
      (edge_lt F u x _ h k).symm (edge_top F u x k).symm
      (edge_top F u x (lt_trans h k)).symm
      (FiniteHigherCell.identitySquare (F.restriction h) (Pseudofunctor.id _) ((F.comparison h k).hom.app x))
  · have ht' := lt_of_le_of_ne ht e
    exact transportPair _ _ _ (F.comparison h k).hom
      (vertex_lt F u x _ (lt_trans (lt_trans h k) ht')).symm
      (vertex_lt F u x _ (lt_trans k ht')).symm (vertex_lt F u x _ ht').symm
      (edge_lt F u x _ h (lt_trans k ht')).symm (edge_lt F u x _ k ht').symm
      (edge_lt F u x _ (lt_trans h k) ht').symm
      (TripleComponent.component _ _ _ _ _ _ _ _ _ _ (F.associativity h k ht') x)

end ClosedRestrictionPair

namespace ConeSegment
open CategoryTheory Bicategory SquareKit IndexedDiagram IndexedCone
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] (F : IndexedDiagram.Core I) {i j k l : I}
  (h : i < j) (q : j < k) (r : k < l)

structure Segment where
  obj0 : F.fiber i
  obj1 : F.fiber j
  obj2 : F.fiber k
  obj3 : F.fiber l
  edge01 : (F.restriction h).obj obj1 ⟶ obj0
  edge12 : (F.restriction q).obj obj2 ⟶ obj1
  edge23 : (F.restriction r).obj obj3 ⟶ obj2
  edge02 : (F.restriction (lt_trans h q)).obj obj2 ⟶ obj0
  edge13 : (F.restriction (lt_trans q r)).obj obj3 ⟶ obj1
  edge03 : (F.restriction (lt_trans (lt_trans h q) r)).obj obj3 ⟶ obj0
  pair012 : (F.comparison h q).hom.app obj2 ≫ edge02 ≅ (F.restriction h).map edge12 ≫ edge01
  pair123 : (F.comparison q r).hom.app obj3 ≫ edge13 ≅ (F.restriction q).map edge23 ≫ edge12
  pair013 : (F.comparison h (lt_trans q r)).hom.app obj3 ≫ edge03 ≅ (F.restriction h).map edge13 ≫ edge01
  pair023 : (F.comparison (lt_trans h q) r).hom.app obj3 ≫ edge03 ≅ (F.restriction (lt_trans h q)).map edge23 ≫ edge02

variable {F h q r}
theorem Segment.ext {P Q : Segment F h q r}
    (h0 : P.obj0 = Q.obj0) (h1 : P.obj1 = Q.obj1)
    (h2 : P.obj2 = Q.obj2) (h3 : P.obj3 = Q.obj3)
    (e01 : HEq P.edge01 Q.edge01) (e12 : HEq P.edge12 Q.edge12)
    (e23 : HEq P.edge23 Q.edge23) (e02 : HEq P.edge02 Q.edge02)
    (e13 : HEq P.edge13 Q.edge13) (e03 : HEq P.edge03 Q.edge03)
    (p012 : HEq P.pair012 Q.pair012) (p123 : HEq P.pair123 Q.pair123)
    (p013 : HEq P.pair013 Q.pair013) (p023 : HEq P.pair023 Q.pair023) : P = Q := by
  cases P; cases Q
  cases h0; cases h1; cases h2; cases h3
  cases e01; cases e12; cases e23; cases e02; cases e13; cases e03
  cases p012; cases p123; cases p013; cases p023
  rfl

variable (P : Segment F h q r)
def Segment.source :=
  ((F.comparison h q).hom.app ((F.restriction r).obj P.obj3) ≫
    (F.comparison (lt_trans h q) r).hom.app P.obj3) ≫ P.edge03

def Segment.target := (F.restriction h).map ((F.restriction q).map P.edge23) ≫
  ((F.restriction h).map P.edge12 ≫ P.edge01)

def Segment.leftRoute : P.source ≅ P.target :=
  (α_ _ _ _) ≪≫ whiskerLeftIso _ P.pair023 ≪≫ (α_ _ _ _).symm ≪≫
  whiskerRightIso ((F.comparison h q).hom.naturality P.edge23).symm _ ≪≫
  (α_ _ _ _) ≪≫ whiskerLeftIso _ P.pair012

def Segment.rightRoute : P.source ≅ P.target :=
  whiskerRightIso (TripleComponent.component _ _ _ _ _ _ _ _ _ _
    (F.associativity h q r) P.obj3) _ ≪≫ (α_ _ _ _) ≪≫ whiskerLeftIso _ P.pair013 ≪≫
  (α_ _ _ _).symm ≪≫ whiskerRightIso
    (((F.restriction h).mapComp _ _).symm ≪≫ (F.restriction h).map₂Iso P.pair123 ≪≫
      (F.restriction h).mapComp _ _) _ ≪≫ (α_ _ _ _)

def Segment.Coherent : Prop := P.leftRoute = P.rightRoute

variable (h q r)
def extract (P : Pair F) : Segment F h q r where
  obj0 := P.obj i
  obj1 := P.obj j
  obj2 := P.obj k
  obj3 := P.obj l
  edge01 := P.edge h
  edge12 := P.edge q
  edge23 := P.edge r
  edge02 := P.edge (lt_trans h q)
  edge13 := P.edge (lt_trans q r)
  edge03 := P.edge (lt_trans (lt_trans h q) r)
  pair012 := P.pair h q
  pair123 := P.pair q r
  pair013 := P.pair h (lt_trans q r)
  pair023 := P.pair (lt_trans h q) r

theorem extract_coherent (P : Pair F) : (extract h q r P).Coherent ↔
    IndexedCone.leftRoute P h q r = IndexedCone.rightRoute P h q r := Iff.rfl

end ConeSegment

namespace ClosedRestrictionPairComputation
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram IndexedCone
open ClosedRestriction ClosedRestrictionComputation
open scoped Pseudofunctor.StrongTrans
variable {A B C : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B] [Bicategory.{0,0} C]

open ClosedRestrictionPair
theorem transportPair_heq (R : Pseudofunctor B A) (S : Pseudofunctor C B) (T : Pseudofunctor C A)
    (c : S.comp R ⟶ T) {a a' : A} {b b' : B} {d d' : C}
    (ea : a = a') (eb : b = b') (ed : d = d')
    {p : R.obj b ⟶ a} {q : S.obj d ⟶ b} {r : T.obj d ⟶ a}
    {p' : R.obj b' ⟶ a'} {q' : S.obj d' ⟶ b'} {r' : T.obj d' ⟶ a'}
    (ep : HEq p p') (eq : HEq q q') (er : HEq r r')
    (χ : c.app d ≫ r ≅ R.map q ≫ p) : HEq (transportPair R S T c ea eb ed ep eq er χ) χ := by
  cases ea; cases eb; cases ed
  cases ep; cases eq; cases er
  rfl

variable {I : Type} [PartialOrder I] (F : Diagram I) (u : I) (x : F.fiber u)

theorem pair_lt {v w t : I} (ht : t ≤ u) (h : v < w) (k : w < t) (ht' : t < u) :
    HEq (pair F u x ht h k)
      (TripleComponent.component _ _ _ _ _ _ _ _ _ _ (F.associativity h k ht') x) := by
  classical
  dsimp only [pair]
  rw [dite_eq_right (ne_of_lt ht')]
  exact transportPair_heq _ _ _ _ _ _ _ _ _ _ _

theorem pair_top {v w : I} (h : v < w) (k : w < u) :
    HEq (pair F u x le_rfl h k)
      (FiniteHigherCell.identitySquare (F.restriction h) (Pseudofunctor.id _) ((F.comparison h k).hom.app x)) := by
  classical
  dsimp only [pair]
  rw [dite_eq_left rfl]
  exact transportPair_heq _ _ _ _ _ _ _ _ _ _ _

end ClosedRestrictionPairComputation

namespace ClosedRestrictionSegment
open CategoryTheory Bicategory SquareKit IndexedDiagram IndexedCone ConeSegment
open ClosedRestriction ClosedRestrictionPair
open ClosedRestrictionComputation ClosedRestrictionPairComputation
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] (F : Diagram I) (u : I) (x : F.fiber u)
  {i j k l : I} (h : i < j) (q : j < k) (r : k < l)

def closedSegment (hl : l ≤ u) : Segment F.toCore h q r where
  obj0 := vertex F u x i (le_trans (lt_trans (lt_trans h q) r).le hl)
  obj1 := vertex F u x j (le_trans (lt_trans q r).le hl)
  obj2 := vertex F u x k (le_trans r.le hl)
  obj3 := vertex F u x l hl
  edge01 := edge F u x _ h
  edge12 := edge F u x _ q
  edge23 := edge F u x _ r
  edge02 := edge F u x _ (lt_trans h q)
  edge13 := edge F u x _ (lt_trans q r)
  edge03 := edge F u x _ (lt_trans (lt_trans h q) r)
  pair012 := pair F u x _ h q
  pair123 := pair F u x _ q r
  pair013 := pair F u x _ h (lt_trans q r)
  pair023 := pair F u x _ (lt_trans h q) r

def strictSegment (hl : l < u) : Segment F.toCore h q r where
  obj0 := (F.restriction (lt_trans (lt_trans (lt_trans h q) r) hl)).obj x
  obj1 := (F.restriction (lt_trans (lt_trans q r) hl)).obj x
  obj2 := (F.restriction (lt_trans r hl)).obj x
  obj3 := (F.restriction hl).obj x
  edge01 := (F.comparison h (lt_trans (lt_trans q r) hl)).hom.app x
  edge12 := (F.comparison q (lt_trans r hl)).hom.app x
  edge23 := (F.comparison r hl).hom.app x
  edge02 := (F.comparison (lt_trans h q) (lt_trans r hl)).hom.app x
  edge13 := (F.comparison (lt_trans q r) hl).hom.app x
  edge03 := (F.comparison (lt_trans (lt_trans h q) r) hl).hom.app x
  pair012 := TripleComponent.component _ _ _ _ _ _ _ _ _ _
    (F.associativity h q (lt_trans r hl)) x
  pair123 := TripleComponent.component _ _ _ _ _ _ _ _ _ _
    (F.associativity q r hl) x
  pair013 := TripleComponent.component _ _ _ _ _ _ _ _ _ _
    (F.associativity h (lt_trans q r) hl) x
  pair023 := TripleComponent.component _ _ _ _ _ _ _ _ _ _
    (F.associativity (lt_trans h q) r hl) x

theorem closed_strict (hl : l < u) : closedSegment F u x h q r hl.le = strictSegment F u x h q r hl := by
  apply Segment.ext
  · exact vertex_lt F u x _ (lt_trans (lt_trans (lt_trans h q) r) hl)
  · exact vertex_lt F u x _ (lt_trans (lt_trans q r) hl)
  · exact vertex_lt F u x _ (lt_trans r hl)
  · exact vertex_lt F u x _ hl
  · exact edge_lt F u x _ h (lt_trans (lt_trans q r) hl)
  · exact edge_lt F u x _ q (lt_trans r hl)
  · exact edge_lt F u x _ r hl
  · exact edge_lt F u x _ (lt_trans h q) (lt_trans r hl)
  · exact edge_lt F u x _ (lt_trans q r) hl
  · exact edge_lt F u x _ (lt_trans (lt_trans h q) r) hl
  · exact pair_lt F u x _ h q (lt_trans r hl)
  · exact pair_lt F u x _ q r hl
  · exact pair_lt F u x _ h (lt_trans q r) hl
  · exact pair_lt F u x _ (lt_trans h q) r hl

theorem strict_coherent (hl : l < u) : (strictSegment F u x h q r hl).Coherent := by
  apply Iso.ext
  have p := congrArg Iso.hom (F.pentagon h q r hl x)
  dsimp +instances [Segment.leftRoute, Segment.rightRoute, strictSegment,
    Core.chain, NaturalQuad.Data.components, IndexedPentagon.Quad.longRoute,
    IndexedPentagon.Quad.shortRoute, IndexedPentagon.Quad.edge01,
    IndexedPentagon.Quad.edge12, IndexedPentagon.Quad.edge23,
    IndexedPentagon.Quad.edge04, IndexedPentagon.Quad.edge43,
    IndexedPentagon.Quad.mappedMiddle] at p ⊢
  simpa only [Category.assoc] using p.symm

end ClosedRestrictionSegment

namespace ClosedRestrictionEndpoint
open CategoryTheory Bicategory SquareKit IndexedDiagram IndexedCone ConeSegment
open ClosedRestriction ClosedRestrictionPair
open ClosedRestrictionComputation ClosedRestrictionPairComputation
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] (F : Diagram I) (u : I) (x : F.fiber u)
  {i j k : I} (h : i < j) (q : j < k) (r : k < u)

open ClosedRestrictionSegment

def endpointSegment : Segment F.toCore h q r where
  obj0 := (F.restriction (lt_trans (lt_trans h q) r)).obj x
  obj1 := (F.restriction (lt_trans q r)).obj x
  obj2 := (F.restriction r).obj x
  obj3 := x
  edge01 := (F.comparison h (lt_trans q r)).hom.app x
  edge12 := (F.comparison q r).hom.app x
  edge23 := 𝟙 _
  edge02 := (F.comparison (lt_trans h q) r).hom.app x
  edge13 := 𝟙 _
  edge03 := 𝟙 _
  pair012 := TripleComponent.component _ _ _ _ _ _ _ _ _ _ (F.associativity h q r) x
  pair123 := FiniteHigherCell.identitySquare (F.restriction q) (Pseudofunctor.id _) ((F.comparison q r).hom.app x)
  pair013 := FiniteHigherCell.identitySquare (F.restriction h) (Pseudofunctor.id _) ((F.comparison h (lt_trans q r)).hom.app x)
  pair023 := FiniteHigherCell.identitySquare (F.restriction (lt_trans h q)) (Pseudofunctor.id _) ((F.comparison (lt_trans h q) r).hom.app x)

theorem closed_endpoint : closedSegment F u x h q r le_rfl = endpointSegment F u x h q r := by
  apply Segment.ext
  · exact vertex_lt F u x _ (lt_trans (lt_trans h q) r)
  · exact vertex_lt F u x _ (lt_trans q r)
  · exact vertex_lt F u x _ r
  · exact vertex_self F u x le_rfl
  · exact edge_lt F u x _ h (lt_trans q r)
  · exact edge_lt F u x _ q r
  · exact edge_top F u x r
  · exact edge_lt F u x _ (lt_trans h q) r
  · exact edge_top F u x (lt_trans q r)
  · exact edge_top F u x (lt_trans (lt_trans h q) r)
  · exact pair_lt F u x _ h q r
  · exact pair_top F u x q r
  · exact pair_top F u x h (lt_trans q r)
  · exact pair_top F u x (lt_trans h q) r

theorem endpoint_coherent : (endpointSegment F u x h q r).Coherent := by
  let f : Set.Iio u → I := Subtype.val
  have hf : StrictMono f := fun _ _ h => h
  let P := StrictRestrictionCone.cone F u f hf (fun a => a.property) x
  have p := (IndexedConeIdentity.identity P).coherence
    (i := ⟨i, lt_trans (lt_trans h q) r⟩) (j := ⟨j, lt_trans q r⟩) (k := ⟨k, r⟩) h q
  apply Iso.ext
  have hp := congrArg Iso.hom p
  dsimp +instances [Segment.leftRoute, Segment.rightRoute, endpointSegment,
    IndexedConeMapping.leftPair, IndexedConeMapping.rightPair,
    IndexedConeIdentity.identity, IndexedConeIdentity.identityCore,
    P, StrictRestrictionCone.cone, StrictRestrictionCone.pairs,
    IndexedConeReindex.diagram, IndexedConeReindex.core, f] at hp ⊢
  simpa only [Category.assoc] using hp.symm

end ClosedRestrictionEndpoint

namespace ClosedRestrictionCone
open CategoryTheory Bicategory SquareKit IndexedDiagram IndexedCone ConeSegment
open ClosedRestriction ClosedRestrictionPair ClosedRestrictionSegment ClosedRestrictionEndpoint
variable {I : Type} [PartialOrder I] (F : Diagram I) (u : I) (x : F.fiber u)
  {i j k l : I} (h : i < j) (q : j < k) (r : k < l)

theorem closed_coherent (hl : l ≤ u) : (closedSegment F u x h q r hl).Coherent := by
  by_cases e : l = u
  · subst l
    rw [closed_endpoint]
    exact endpoint_coherent F u x h q r
  · have hl' := lt_of_le_of_ne hl e
    rw [closed_strict F u x h q r hl']
    exact strict_coherent F u x h q r hl'

variable {J : Type} [PartialOrder J] (f : J → I) (hf : StrictMono f) (hu : ∀ j, f j ≤ u)

def pairs : Pair (IndexedConeReindex.core f hf F.toCore) where
  obj j := vertex F u x (f j) (hu j)
  edge {_ j} h := ClosedRestriction.edge F u x (hu j) (hf h)
  edge_isEquivalenceArrow {_ j} h := edge_equivalence F u x (hu j) (hf h)
  pair {_ _ k} h q := ClosedRestrictionPair.pair F u x (hu k) (hf h) (hf q)

def cone : Cone (IndexedConeReindex.diagram f hf F) where
  toPair := pairs F u x f hf hu
  coherence {_ _ _ l} h q r := closed_coherent F u x (hf h) (hf q) (hf r) (hu l)

end ClosedRestrictionCone

end SquareKit.FiniteOverlap
