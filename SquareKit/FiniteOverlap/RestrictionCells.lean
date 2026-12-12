import SquareKit.FiniteOverlap.RestrictionSquares

/-! Cell compatibility and comparison at an endpoint. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section
namespace SquareKit.FiniteOverlap

namespace SquareCellBoundary
open CategoryTheory Bicategory SquareKit
variable {A B : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B] (R : Pseudofunctor B A)

structure Boundary where
  a : A
  b : A
  c : B
  d : B
  p : R.obj c ⟶ a
  q : R.obj d ⟶ b
  v0 : a ⟶ b
  v1 : a ⟶ b
  w0 : c ⟶ d
  w1 : c ⟶ d
  square0 : p ≫ v0 ≅ R.map w0 ≫ q
  square1 : p ≫ v1 ≅ R.map w1 ≫ q
  lower : v0 ⟶ v1
  upper : w0 ⟶ w1

variable {R}
theorem Boundary.ext {P Q : Boundary R}
    (ha : P.a = Q.a) (hb : P.b = Q.b) (hc : P.c = Q.c) (hd : P.d = Q.d)
    (hp : HEq P.p Q.p) (hq : HEq P.q Q.q)
    (hv0 : HEq P.v0 Q.v0) (hv1 : HEq P.v1 Q.v1)
    (hw0 : HEq P.w0 Q.w0) (hw1 : HEq P.w1 Q.w1)
    (hs0 : HEq P.square0 Q.square0) (hs1 : HEq P.square1 Q.square1)
    (hl : HEq P.lower Q.lower) (hu : HEq P.upper Q.upper) : P = Q := by
  cases P; cases Q
  cases ha; cases hb; cases hc; cases hd
  cases hp; cases hq; cases hv0; cases hv1; cases hw0; cases hw1
  cases hs0; cases hs1; cases hl; cases hu
  rfl

def Boundary.Coherent (P : Boundary R) : Prop :=
  P.p ◁ P.lower ≫ P.square1.hom = P.square0.hom ≫ R.map₂ P.upper ▷ P.q

end SquareCellBoundary

namespace ClosedRestrictionCell
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram IndexedCone
open ClosedRestriction ClosedRestrictionComputation ClosedRestrictionSquare
open ClosedRestrictionSquareComputation SquareCellBoundary
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] (F : Diagram I) (u : I)
  {x y : F.fiber u} {a b : x ⟶ y} (m : a ⟶ b)

theorem cell_lt {v : I} (hv : v ≤ u) (h : v < u) :
    HEq ((vertexPseudo F u v hv).map₂ m) ((F.restriction h).map₂ m) := by
  rw [vertexPseudo_lt F u v hv h]

theorem cell_top : HEq ((vertexPseudo F u u le_rfl).map₂ m) m := by
  rw [vertexPseudo_self]
  rfl

variable {v w : I} (hw : w ≤ u) (h : v < w)
def closedBoundary : Boundary (F.restriction h) where
  a := vertex F u x v (le_trans h.le hw)
  b := vertex F u y v (le_trans h.le hw)
  c := vertex F u x w hw
  d := vertex F u y w hw
  p := edge F u x hw h
  q := edge F u y hw h
  v0 := (vertexPseudo F u v (le_trans h.le hw)).map a
  v1 := (vertexPseudo F u v (le_trans h.le hw)).map b
  w0 := (vertexPseudo F u w hw).map a
  w1 := (vertexPseudo F u w hw).map b
  square0 := square F u a hw h
  square1 := square F u b hw h
  lower := (vertexPseudo F u v (le_trans h.le hw)).map₂ m
  upper := (vertexPseudo F u w hw).map₂ m

def strictBoundary (hw' : w < u) : Boundary (F.restriction h) where
  a := (F.restriction (lt_trans h hw')).obj x
  b := (F.restriction (lt_trans h hw')).obj y
  c := (F.restriction hw').obj x
  d := (F.restriction hw').obj y
  p := (F.comparison h hw').hom.app x
  q := (F.comparison h hw').hom.app y
  v0 := (F.restriction (lt_trans h hw')).map a
  v1 := (F.restriction (lt_trans h hw')).map b
  w0 := (F.restriction hw').map a
  w1 := (F.restriction hw').map b
  square0 := ((F.comparison h hw').hom.naturality a).symm
  square1 := ((F.comparison h hw').hom.naturality b).symm
  lower := (F.restriction (lt_trans h hw')).map₂ m
  upper := (F.restriction hw').map₂ m

theorem closed_strict (hw' : w < u) : closedBoundary F u m hw h = strictBoundary F u m h hw' := by
  apply Boundary.ext
  · exact vertex_lt F u x _ (lt_trans h hw')
  · exact vertex_lt F u y _ (lt_trans h hw')
  · exact vertex_lt F u x _ hw'
  · exact vertex_lt F u y _ hw'
  · exact edge_lt F u x _ h hw'
  · exact edge_lt F u y _ h hw'
  · exact map_lt F u a _ (lt_trans h hw')
  · exact map_lt F u b _ (lt_trans h hw')
  · exact map_lt F u a _ hw'
  · exact map_lt F u b _ hw'
  · exact square_lt F u a _ h hw'
  · exact square_lt F u b _ h hw'
  · exact cell_lt F u m _ (lt_trans h hw')
  · exact cell_lt F u m _ hw'

theorem strict_coherent (hw' : w < u) : (strictBoundary F u m h hw').Coherent := by
  let c := (F.comparison h hw').hom
  have p := congrArg (fun z => (c.naturality a).inv ≫ z ≫ (c.naturality b).inv)
    (c.naturality_naturality m)
  dsimp +instances [Boundary.Coherent, strictBoundary, c, Pseudofunctor.comp] at p ⊢
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc] using p.symm

end ClosedRestrictionCell

namespace ClosedRestrictionCellEndpoint
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram IndexedCone
open ClosedRestriction ClosedRestrictionComputation ClosedRestrictionSquare
open ClosedRestrictionSquareComputation SquareCellBoundary
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] (F : Diagram I) (u : I)
  {x y : F.fiber u} {a b : x ⟶ y} (m : a ⟶ b)

open ClosedRestrictionCell
variable {v : I} (h : v < u)
def endpointBoundary : Boundary (F.restriction h) where
  a := (F.restriction h).obj x
  b := (F.restriction h).obj y
  c := x
  d := y
  p := 𝟙 _
  q := 𝟙 _
  v0 := (F.restriction h).map a
  v1 := (F.restriction h).map b
  w0 := a
  w1 := b
  square0 := (λ_ ((F.restriction h).map a)) ≪≫ (ρ_ ((F.restriction h).map a)).symm
  square1 := (λ_ ((F.restriction h).map b)) ≪≫ (ρ_ ((F.restriction h).map b)).symm
  lower := (F.restriction h).map₂ m
  upper := m

theorem closed_endpoint : closedBoundary F u m le_rfl h = endpointBoundary F u m h := by
  apply Boundary.ext
  · exact vertex_lt F u x _ h
  · exact vertex_lt F u y _ h
  · exact vertex_self F u x le_rfl
  · exact vertex_self F u y le_rfl
  · exact edge_top F u x h
  · exact edge_top F u y h
  · exact map_lt F u a _ h
  · exact map_lt F u b _ h
  · exact map_top F u a
  · exact map_top F u b
  · exact square_top F u a h
  · exact square_top F u b h
  · exact cell_lt F u m _ h
  · exact cell_top F u m

theorem endpoint_coherent : (endpointBoundary F u m h).Coherent := by
  dsimp only [Boundary.Coherent, endpointBoundary, Iso.trans_hom, Iso.symm_hom]
  simp only [Category.assoc, leftUnitor_naturality_assoc]
  rw [rightUnitor_inv_naturality]

variable {w : I} (hw : w ≤ u) (hv : v < w)
theorem closed_coherent : (closedBoundary F u m hw hv).Coherent := by
  by_cases e : w = u
  · subst w
    rw [closed_endpoint]
    exact endpoint_coherent F u m hv
  · have hw' := lt_of_le_of_ne hw e
    rw [closed_strict F u m hw hv hw']
    exact strict_coherent F u m hv hw'

variable {J : Type} [PartialOrder J] (f : J → I) (hf : StrictMono f) (hu : ∀ j, f j ≤ u)
def cell : IndexedConeMapping.Cell (ClosedRestrictionMap.arrow F u a f hf hu)
    (ClosedRestrictionMap.arrow F u b f hf hu) where
  obj j := (vertexPseudo F u (f j) (hu j)).map₂ m
  edge {_ j} h := closed_coherent F u m (hu j) (hf h)

end ClosedRestrictionCellEndpoint

namespace ClosedRestrictionComparison
open CategoryTheory Bicategory SquareKit IndexedDiagram
open ClosedRestriction ClosedRestrictionComputation ClosedRestrictionSquare
open ClosedRestrictionSquareComputation
open scoped Pseudofunctor.StrongTrans
variable {A B : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B]

def identityComparison (R : Pseudofunctor A B) :
    Bicategory.Equivalence ((Pseudofunctor.id A).comp R) R :=
  PointwiseInverse.equivalence
    (PseudofunctorCoherence.retarget (𝟙 ((Pseudofunctor.id A).comp R))
      (PseudofunctorComposition.id_comp R) rfl)
    (fun x => Bicategory.Equivalence.id (R.obj x)) rfl

theorem identityComparison_app (R : Pseudofunctor A B) (x : A) :
    (identityComparison R).hom.app x = 𝟙 (R.obj x) := rfl

theorem identityComparison_naturality (R : Pseudofunctor A B) {x y : A} (a : x ⟶ y) :
    (identityComparison R).hom.naturality a = (ρ_ (R.map a)) ≪≫ (λ_ (R.map a)).symm := rfl

variable {I : Type} [PartialOrder I] (F : Diagram I) (u : I) {v w : I} (hw : w ≤ u) (h : v < w)
def comparison : Bicategory.Equivalence
    ((vertexPseudo F u w hw).comp (F.restriction h)) (vertexPseudo F u v (le_trans h.le hw)) := by
  classical
  by_cases e : w = u
  · subst w
    simpa only [vertexPseudo_self, vertexPseudo_lt F u v _ h] using identityComparison (F.restriction h)
  · have hw' := lt_of_le_of_ne hw e
    simpa only [vertexPseudo_lt F u w hw hw', vertexPseudo_lt F u v _ (lt_trans h hw')] using
      F.comparison h hw'

end ClosedRestrictionComparison

namespace ClosedRestrictionComparisonComputation
open CategoryTheory Bicategory SquareKit IndexedDiagram
open ClosedRestriction ClosedRestrictionComputation ClosedRestrictionSquare
open ClosedRestrictionSquareComputation ClosedRestrictionComparison
open scoped Pseudofunctor.StrongTrans
variable {A B : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B]

theorem cast_app {P Q P' Q' : Pseudofunctor A B} (hp : P = P') (hq : Q = Q')
    (e : Bicategory.Equivalence P Q) (h : Bicategory.Equivalence P Q = Bicategory.Equivalence P' Q')
    (x : A) : HEq ((cast h e).hom.app x) (e.hom.app x) := by
  cases hp; cases hq; rfl

theorem cast_naturality {P Q P' Q' : Pseudofunctor A B} (hp : P = P') (hq : Q = Q')
    (e : Bicategory.Equivalence P Q) (h : Bicategory.Equivalence P Q = Bicategory.Equivalence P' Q')
    {x y : A} (a : x ⟶ y) : HEq ((cast h e).hom.naturality a).symm (e.hom.naturality a).symm := by
  cases hp; cases hq; rfl

variable {I : Type} [PartialOrder I] (F : Diagram I) (u : I) {v w : I} (hw : w ≤ u) (h : v < w)

theorem comparison_app (x : F.fiber u) : (comparison F u hw h).hom.app x = edge F u x hw h := by
  classical
  apply eq_of_heq
  by_cases e : w = u
  · subst w
    apply HEq.trans ?_ (edge_top F u x h).symm
    dsimp only [comparison]
    rw [dite_eq_left rfl]
    apply cast_app
    · rw [vertexPseudo_self]
    · rw [vertexPseudo_lt F u v _ h]
  · have hw' := lt_of_le_of_ne hw e
    apply HEq.trans ?_ (edge_lt F u x hw h hw').symm
    dsimp only [comparison]
    rw [dite_eq_right e]
    apply cast_app
    · rw [vertexPseudo_lt F u w hw hw']
    · rw [vertexPseudo_lt F u v _ (lt_trans h hw')]

theorem comparison_square {x y : F.fiber u} (a : x ⟶ y) :
    HEq ((comparison F u hw h).hom.naturality a).symm (square F u a hw h) := by
  classical
  by_cases e : w = u
  · subst w
    apply HEq.trans ?_ (square_top F u a h).symm
    dsimp only [comparison]
    rw [dite_eq_left rfl]
    apply cast_naturality
    · rw [vertexPseudo_self]
    · rw [vertexPseudo_lt F u v _ h]
  · have hw' := lt_of_le_of_ne hw e
    apply HEq.trans ?_ (square_lt F u a hw h hw').symm
    dsimp only [comparison]
    rw [dite_eq_right e]
    apply cast_naturality
    · rw [vertexPseudo_lt F u w hw hw']
    · rw [vertexPseudo_lt F u v _ (lt_trans h hw')]

end ClosedRestrictionComparisonComputation

namespace NormalizedRestrictionComparison
open CategoryTheory Bicategory SquareKit IndexedDiagram
open ClosedRestriction ClosedRestrictionComparison
open scoped Pseudofunctor.StrongTrans
variable {A B : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B]

def rightIdentityComparison (R : Pseudofunctor A B) :
    Bicategory.Equivalence (R.comp (Pseudofunctor.id B)) R :=
  PointwiseInverse.equivalence
    (PseudofunctorCoherence.retarget (𝟙 (R.comp (Pseudofunctor.id B)))
      (PseudofunctorComposition.comp_id R) rfl)
    (fun x => Bicategory.Equivalence.id (R.obj x)) rfl

variable {I : Type} [PartialOrder I] (F : Diagram I) (u : I) {v w : I} (hw : w ≤ u) (h : v ≤ w)
def comparison : Bicategory.Equivalence
    ((vertexPseudo F u w hw).comp (vertexPseudo F w v h)) (vertexPseudo F u v (le_trans h hw)) := by
  classical
  by_cases e : v = w
  · subst v
    simpa only [vertexPseudo_self] using rightIdentityComparison (vertexPseudo F u w hw)
  · have h' := lt_of_le_of_ne h e
    simpa only [vertexPseudo_lt F w v h h'] using ClosedRestrictionComparison.comparison F u hw h'

end NormalizedRestrictionComparison

end SquareKit.FiniteOverlap
