import SquareKit.FiniteOverlap.RestrictionPairs

/-! Restriction along arrows and the unit cases of square pasting. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section
namespace SquareKit.FiniteOverlap

namespace ClosedRestrictionSquare
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram IndexedCone
open ClosedRestriction ClosedRestrictionComputation
open scoped Pseudofunctor.StrongTrans
variable {A B : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B]

def transportSquare (R : Pseudofunctor B A)
    {a a' b b' : A} {c c' d d' : B}
    (ea : a = a') (eb : b = b') (ec : c = c') (ed : d = d')
    {p : R.obj c ⟶ a} {q : R.obj d ⟶ b} {v : a ⟶ b} {w : c ⟶ d}
    {p' : R.obj c' ⟶ a'} {q' : R.obj d' ⟶ b'} {v' : a' ⟶ b'} {w' : c' ⟶ d'}
    (ep : HEq p p') (eq : HEq q q') (ev : HEq v v') (ew : HEq w w')
    (χ : p ≫ v ≅ R.map w ≫ q) : p' ≫ v' ≅ R.map w' ≫ q' := by
  cases ea; cases eb; cases ec; cases ed
  cases ep; cases eq; cases ev; cases ew
  exact χ

variable {I : Type} [PartialOrder I] (F : Diagram I) (u : I)
  {x y : F.fiber u} (a : x ⟶ y)

theorem map_lt {v : I} (hv : v ≤ u) (h : v < u) :
    HEq ((vertexPseudo F u v hv).map a) ((F.restriction h).map a) := by
  rw [vertexPseudo_lt F u v hv h]

theorem map_top : HEq ((vertexPseudo F u u le_rfl).map a) a := by
  rw [vertexPseudo_self]
  rfl

def square {v w : I} (hw : w ≤ u) (h : v < w) :
    edge F u x hw h ≫ (vertexPseudo F u v (le_trans h.le hw)).map a ≅
      (F.restriction h).map ((vertexPseudo F u w hw).map a) ≫ edge F u y hw h := by
  classical
  by_cases e : w = u
  · subst w
    exact transportSquare (F.restriction h)
      (vertex_lt F u x _ h).symm (vertex_lt F u y _ h).symm
      (vertex_self F u x hw).symm (vertex_self F u y hw).symm
      (edge_top F u x h).symm (edge_top F u y h).symm
      (map_lt F u a _ h).symm (map_top F u a).symm
      ((λ_ ((F.restriction h).map a)) ≪≫ (ρ_ ((F.restriction h).map a)).symm)
  · have hw' := lt_of_le_of_ne hw e
    exact transportSquare (F.restriction h)
      (vertex_lt F u x _ (lt_trans h hw')).symm (vertex_lt F u y _ (lt_trans h hw')).symm
      (vertex_lt F u x _ hw').symm (vertex_lt F u y _ hw').symm
      (edge_lt F u x _ h hw').symm (edge_lt F u y _ h hw').symm
      (map_lt F u a _ (lt_trans h hw')).symm (map_lt F u a _ hw').symm
      ((F.comparison h hw').hom.naturality a).symm

end ClosedRestrictionSquare

namespace EndpointMapLaw
open CategoryTheory Bicategory SquareKit FiniteHigherCell
open scoped Pseudofunctor.StrongTrans
variable {A B C : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B] [Bicategory.{0,0} C]
  (R : Pseudofunctor B A) (S : Pseudofunctor C B) (T : Pseudofunctor C A)
  (c : S.comp R ⟶ T) {x y : C} (f : x ⟶ y)

def leftRoute : (c.app x ≫ 𝟙 (T.obj x)) ≫ T.map f ≅ R.map (S.map f) ≫ (R.map (𝟙 (S.obj y)) ≫ c.app y) :=
  whiskerRightIso (identitySquare R (Pseudofunctor.id A) (c.app x)) (T.map f) ≪≫
  (α_ _ _ _) ≪≫ whiskerLeftIso _ (c.naturality f).symm ≪≫ (α_ _ _ _).symm ≪≫
  whiskerRightIso (((R.mapComp (𝟙 (S.obj x)) (S.map f)).symm) ≪≫
    R.map₂Iso ((λ_ (S.map f)) ≪≫ (ρ_ (S.map f)).symm) ≪≫
    R.mapComp (S.map f) (𝟙 (S.obj y))) _ ≪≫ (α_ _ _ _)

def rightRoute : (c.app x ≫ 𝟙 (T.obj x)) ≫ T.map f ≅ R.map (S.map f) ≫ (R.map (𝟙 (S.obj y)) ≫ c.app y) :=
  (α_ _ _ _) ≪≫ whiskerLeftIso _ ((λ_ (T.map f)) ≪≫ (ρ_ (T.map f)).symm) ≪≫
  (α_ _ _ _).symm ≪≫ whiskerRightIso (c.naturality f).symm _ ≪≫ (α_ _ _ _) ≪≫
  whiskerLeftIso _ (identitySquare R (Pseudofunctor.id A) (c.app y))

theorem coherent : leftRoute R S T c f = rightRoute R S T c f := by
  apply Iso.ext
  dsimp only [leftRoute, rightRoute, identitySquare, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  simp [R.map₂_left_unitor, R.map₂_right_unitor, R.map₂_iso_inv,
    Pseudofunctor.id, Category.assoc]

  simp only [associator_naturality_left_assoc, Iso.inv_hom_id_assoc]
  rw [← whisker_exchange_assoc]
  simp only [← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  simp

end EndpointMapLaw

namespace ConeTriangle
open CategoryTheory Bicategory SquareKit IndexedDiagram IndexedCone
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] (F : IndexedDiagram.Core I) {i j k : I}
  (h : i < j) (q : j < k)

structure Triangle where
  obj0 : F.fiber i
  obj1 : F.fiber j
  obj2 : F.fiber k
  edge01 : (F.restriction h).obj obj1 ⟶ obj0
  edge12 : (F.restriction q).obj obj2 ⟶ obj1
  edge02 : (F.restriction (lt_trans h q)).obj obj2 ⟶ obj0
  pair012 : (F.comparison h q).hom.app obj2 ≫ edge02 ≅ (F.restriction h).map edge12 ≫ edge01

variable {F h q}
theorem Triangle.ext {P Q : Triangle F h q}
    (h0 : P.obj0 = Q.obj0) (h1 : P.obj1 = Q.obj1) (h2 : P.obj2 = Q.obj2)
    (e01 : HEq P.edge01 Q.edge01) (e12 : HEq P.edge12 Q.edge12)
    (e02 : HEq P.edge02 Q.edge02) (p012 : HEq P.pair012 Q.pair012) : P = Q := by
  cases P; cases Q
  cases h0; cases h1; cases h2
  cases e01; cases e12; cases e02; cases p012
  rfl

structure Map (P Q : Triangle F h q) where
  obj0 : P.obj0 ⟶ Q.obj0
  obj1 : P.obj1 ⟶ Q.obj1
  obj2 : P.obj2 ⟶ Q.obj2
  square01 : P.edge01 ≫ obj0 ≅ (F.restriction h).map obj1 ≫ Q.edge01
  square12 : P.edge12 ≫ obj1 ≅ (F.restriction q).map obj2 ≫ Q.edge12
  square02 : P.edge02 ≫ obj0 ≅ (F.restriction (lt_trans h q)).map obj2 ≫ Q.edge02

variable {P Q P' Q' : Triangle F h q}
theorem Map.hext {a : Map P Q} {b : Map P' Q'} (hp : P = P') (hq : Q = Q')
    (h0 : HEq a.obj0 b.obj0) (h1 : HEq a.obj1 b.obj1) (h2 : HEq a.obj2 b.obj2)
    (s01 : HEq a.square01 b.square01) (s12 : HEq a.square12 b.square12)
    (s02 : HEq a.square02 b.square02) : HEq a b := by
  cases hp; cases hq
  cases a; cases b
  cases h0; cases h1; cases h2; cases s01; cases s12; cases s02
  rfl

variable (a : Map P Q)
def Map.source := ((F.comparison h q).hom.app P.obj2 ≫ P.edge02) ≫ a.obj0
def Map.target := (F.restriction h).map ((F.restriction q).map a.obj2) ≫
  ((F.restriction h).map Q.edge12 ≫ Q.edge01)

def Map.leftRoute : a.source ≅ a.target :=
  whiskerRightIso P.pair012 _ ≪≫ (α_ _ _ _) ≪≫ whiskerLeftIso _ a.square01 ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso
      (((F.restriction h).mapComp _ _).symm ≪≫ (F.restriction h).map₂Iso a.square12 ≪≫
        (F.restriction h).mapComp _ _) _ ≪≫ (α_ _ _ _)

def Map.rightRoute : a.source ≅ a.target :=
  (α_ _ _ _) ≪≫ whiskerLeftIso _ a.square02 ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso ((F.comparison h q).hom.naturality a.obj2).symm _ ≪≫
    (α_ _ _ _) ≪≫ whiskerLeftIso _ Q.pair012

def Map.Coherent : Prop := a.leftRoute = a.rightRoute

theorem Map.coherent_transport {a : Map P Q} {b : Map P' Q'} (hp : P = P') (hq : Q = Q')
    (hab : HEq a b) (hb : b.Coherent) : a.Coherent := by
  cases hp; cases hq; cases hab
  exact hb

end ConeTriangle

namespace ClosedRestrictionSquareComputation
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram IndexedCone
open ClosedRestriction ClosedRestrictionComputation
open scoped Pseudofunctor.StrongTrans
variable {A B : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B]

open ClosedRestrictionSquare
theorem transportSquare_heq (R : Pseudofunctor B A)
    {a a' b b' : A} {c c' d d' : B}
    (ea : a = a') (eb : b = b') (ec : c = c') (ed : d = d')
    {p : R.obj c ⟶ a} {q : R.obj d ⟶ b} {v : a ⟶ b} {w : c ⟶ d}
    {p' : R.obj c' ⟶ a'} {q' : R.obj d' ⟶ b'} {v' : a' ⟶ b'} {w' : c' ⟶ d'}
    (ep : HEq p p') (eq : HEq q q') (ev : HEq v v') (ew : HEq w w')
    (χ : p ≫ v ≅ R.map w ≫ q) : HEq (transportSquare R ea eb ec ed ep eq ev ew χ) χ := by
  cases ea; cases eb; cases ec; cases ed
  cases ep; cases eq; cases ev; cases ew
  rfl

variable {I : Type} [PartialOrder I] (F : Diagram I) (u : I)
  {x y : F.fiber u} (a : x ⟶ y)

theorem square_lt {v w : I} (hw : w ≤ u) (h : v < w) (hw' : w < u) :
    HEq (square F u a hw h) ((F.comparison h hw').hom.naturality a).symm := by
  classical
  dsimp only [square]
  rw [dite_eq_right (ne_of_lt hw')]
  exact transportSquare_heq _ _ _ _ _ _ _ _ _ _

theorem square_top {v : I} (h : v < u) :
    HEq (square F u a le_rfl h)
      ((λ_ ((F.restriction h).map a)) ≪≫ (ρ_ ((F.restriction h).map a)).symm) := by
  classical
  dsimp only [square]
  rw [dite_eq_left rfl]
  exact transportSquare_heq _ _ _ _ _ _ _ _ _ _

end ClosedRestrictionSquareComputation

namespace ClosedRestrictionTriangle
open CategoryTheory Bicategory SquareKit IndexedDiagram IndexedCone ConeTriangle
open ClosedRestriction ClosedRestrictionPair ClosedRestrictionComputation
open ClosedRestrictionPairComputation ClosedRestrictionSquare ClosedRestrictionSquareComputation
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] (F : Diagram I) (u : I)
  {i j k : I} (h : i < j) (q : j < k)

def closed (x : F.fiber u) (hk : k ≤ u) : Triangle F.toCore h q where
  obj0 := vertex F u x i (le_trans (lt_trans h q).le hk)
  obj1 := vertex F u x j (le_trans q.le hk)
  obj2 := vertex F u x k hk
  edge01 := edge F u x _ h
  edge12 := edge F u x _ q
  edge02 := edge F u x _ (lt_trans h q)
  pair012 := pair F u x _ h q

def strict (x : F.fiber u) (hk : k < u) : Triangle F.toCore h q where
  obj0 := (F.restriction (lt_trans (lt_trans h q) hk)).obj x
  obj1 := (F.restriction (lt_trans q hk)).obj x
  obj2 := (F.restriction hk).obj x
  edge01 := (F.comparison h (lt_trans q hk)).hom.app x
  edge12 := (F.comparison q hk).hom.app x
  edge02 := (F.comparison (lt_trans h q) hk).hom.app x
  pair012 := TripleComponent.component _ _ _ _ _ _ _ _ _ _ (F.associativity h q hk) x

theorem closed_strict (x : F.fiber u) (hk : k < u) : closed F u h q x hk.le = strict F u h q x hk := by
  apply Triangle.ext
  · exact vertex_lt F u x _ (lt_trans (lt_trans h q) hk)
  · exact vertex_lt F u x _ (lt_trans q hk)
  · exact vertex_lt F u x _ hk
  · exact edge_lt F u x _ h (lt_trans q hk)
  · exact edge_lt F u x _ q hk
  · exact edge_lt F u x _ (lt_trans h q) hk
  · exact pair_lt F u x _ h q hk

variable {x y : F.fiber u} (a : x ⟶ y)

def closedMap (hk : k ≤ u) : Map (closed F u h q x hk) (closed F u h q y hk) where
  obj0 := (vertexPseudo F u i (le_trans (lt_trans h q).le hk)).map a
  obj1 := (vertexPseudo F u j (le_trans q.le hk)).map a
  obj2 := (vertexPseudo F u k hk).map a
  square01 := square F u a _ h
  square12 := square F u a _ q
  square02 := square F u a _ (lt_trans h q)

def strictMap (hk : k < u) : Map (strict F u h q x hk) (strict F u h q y hk) where
  obj0 := (F.restriction (lt_trans (lt_trans h q) hk)).map a
  obj1 := (F.restriction (lt_trans q hk)).map a
  obj2 := (F.restriction hk).map a
  square01 := ((F.comparison h (lt_trans q hk)).hom.naturality a).symm
  square12 := ((F.comparison q hk).hom.naturality a).symm
  square02 := ((F.comparison (lt_trans h q) hk).hom.naturality a).symm

theorem closedMap_strict (hk : k < u) : HEq (closedMap F u h q a hk.le) (strictMap F u h q a hk) := by
  apply Map.hext (closed_strict F u h q x hk) (closed_strict F u h q y hk)
  · exact map_lt F u a _ (lt_trans (lt_trans h q) hk)
  · exact map_lt F u a _ (lt_trans q hk)
  · exact map_lt F u a _ hk
  · exact square_lt F u a _ h (lt_trans q hk)
  · exact square_lt F u a _ q hk
  · exact square_lt F u a _ (lt_trans h q) hk

theorem strictMap_coherent (hk : k < u) : (strictMap F u h q a hk).Coherent := by
  let f : Set.Iio u → I := Subtype.val
  have hf : StrictMono f := fun _ _ h => h
  have p := (StrictRestrictionMap.arrow F u f hf (fun a => a.property) a).coherence
    (i := ⟨i, lt_trans (lt_trans h q) hk⟩) (j := ⟨j, lt_trans q hk⟩) (k := ⟨k, hk⟩) h q
  exact p

end ClosedRestrictionTriangle

namespace ClosedRestrictionTriangleEndpoint
open CategoryTheory Bicategory SquareKit IndexedDiagram IndexedCone ConeTriangle
open ClosedRestriction ClosedRestrictionPair ClosedRestrictionComputation
open ClosedRestrictionPairComputation ClosedRestrictionSquare ClosedRestrictionSquareComputation
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] (F : Diagram I) (u : I)
  {i j : I} (h : i < j) (q : j < u)

open ClosedRestrictionTriangle

def endpoint (x : F.fiber u) : Triangle F.toCore h q where
  obj0 := (F.restriction (lt_trans h q)).obj x
  obj1 := (F.restriction q).obj x
  obj2 := x
  edge01 := (F.comparison h q).hom.app x
  edge12 := 𝟙 _
  edge02 := 𝟙 _
  pair012 := FiniteHigherCell.identitySquare (F.restriction h) (Pseudofunctor.id _) ((F.comparison h q).hom.app x)

theorem closed_endpoint (x : F.fiber u) : closed F u h q x le_rfl = endpoint F u h q x := by
  apply Triangle.ext
  · exact vertex_lt F u x _ (lt_trans h q)
  · exact vertex_lt F u x _ q
  · exact vertex_self F u x le_rfl
  · exact edge_lt F u x _ h q
  · exact edge_top F u x q
  · exact edge_top F u x (lt_trans h q)
  · exact pair_top F u x h q

variable {x y : F.fiber u} (a : x ⟶ y)
def endpointMap : Map (endpoint F u h q x) (endpoint F u h q y) where
  obj0 := (F.restriction (lt_trans h q)).map a
  obj1 := (F.restriction q).map a
  obj2 := a
  square01 := ((F.comparison h q).hom.naturality a).symm
  square12 := (λ_ ((F.restriction q).map a)) ≪≫ (ρ_ ((F.restriction q).map a)).symm
  square02 := (λ_ ((F.restriction (lt_trans h q)).map a)) ≪≫ (ρ_ ((F.restriction (lt_trans h q)).map a)).symm

theorem closedMap_endpoint : HEq (closedMap F u h q a le_rfl) (endpointMap F u h q a) := by
  apply Map.hext (closed_endpoint F u h q x) (closed_endpoint F u h q y)
  · exact map_lt F u a _ (lt_trans h q)
  · exact map_lt F u a _ q
  · exact map_top F u a
  · exact square_lt F u a _ h q
  · exact square_top F u a q
  · exact square_top F u a (lt_trans h q)

theorem endpointMap_coherent : (endpointMap F u h q a).Coherent :=
  EndpointMapLaw.coherent (F.restriction h) (F.restriction q)
    (F.restriction (lt_trans h q)) (F.comparison h q).hom a

end ClosedRestrictionTriangleEndpoint

namespace ClosedRestrictionMap
open CategoryTheory Bicategory SquareKit IndexedDiagram IndexedCone ConeTriangle
open ClosedRestriction ClosedRestrictionSquare ClosedRestrictionCone
open ClosedRestrictionTriangle ClosedRestrictionTriangleEndpoint IndexedConeMapping
variable {I : Type} [PartialOrder I] (F : Diagram I) (u : I)
  {i j k : I} (h : i < j) (q : j < k) {x y : F.fiber u} (a : x ⟶ y)

theorem closedMap_coherent (hk : k ≤ u) : (closedMap F u h q a hk).Coherent := by
  by_cases e : k = u
  · subst k
    exact Map.coherent_transport (closed_endpoint F u h q x) (closed_endpoint F u h q y)
      (closedMap_endpoint F u h q a) (endpointMap_coherent F u h q a)
  · have hk' := lt_of_le_of_ne hk e
    exact Map.coherent_transport (closed_strict F u h q x hk') (closed_strict F u h q y hk')
      (closedMap_strict F u h q a hk') (strictMap_coherent F u h q a hk')

variable {J : Type} [PartialOrder J] (f : J → I) (hf : StrictMono f) (hu : ∀ j, f j ≤ u)

def core : ArrowCore (cone F u x f hf hu) (cone F u y f hf hu) where
  obj j := (vertexPseudo F u (f j) (hu j)).map a
  edge {_ j} h := square F u a (hu j) (hf h)

def arrow : Arrow (cone F u x f hf hu) (cone F u y f hf hu) where
  toArrowCore := core F u a f hf hu
  coherence {_ _ k} h q := closedMap_coherent F u (hf h) (hf q) a (hu k)

end ClosedRestrictionMap

end SquareKit.FiniteOverlap
