import SquareKit.FiniteOverlap.ProjectedSquares

/-! Extension and exact recovery of singleton transformations. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section
namespace SquareKit.FiniteOverlap

namespace AtomicMapping
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram IndexedMapping
open IndexedMap IndexedMapTriple IndexedMapComposition IndexedSquare
open SquareKit.PseudofunctorMapping SquareKit.PseudofunctorPostcomposition
open FiniteHigherCell SquareCoherence Precompose IndexedProduct
open scoped Pseudofunctor.StrongTrans
variable {α : Type} {S T : Diagram (Finset α)}
  (hT : IndexedCompletionUnit.Effective T)
  {H K J : IndexedMapTriple.Map S T}
  {i j k : Finset α} (h : i < j) (q : j < k)
def Component (H K : IndexedMapTriple.Map S T) := ∀ i, H.obj i ⟶ K.obj i

def Square (b : Component H K) {i j : Finset α} (h : i < j) :=
  (H.edge h).hom ≫ postTrans (T.restriction h) (b j) ≅
    preTrans (S.restriction h) (b i) ≫ (K.edge h).hom

structure Legs (H K : IndexedMapTriple.Map S T) where
  obj : Component H K
  atom {p : α} {j : Finset α} (h : ({p} : Finset α) < j) : Square obj h

variable (a : Legs H K)

def liftEdge (w : Wide i) : Square a.obj h := by
  let : ∀ x y, ((assemble (fun p : i => T.fiber {p.val})
    (fun p => T.restriction (below w p))).mapFunctor x y).IsEquivalence := (strict_local hT w).2
  let f := FamilyRestriction.family (fun p : i => T.restriction (below w p))
    ((S.restriction h).comp (H.obj i)) ((K.obj j).comp (T.restriction h))
  exact f.preimageIso (Pi.isoMk (fun p => projected a.obj (below w p) h
    (a.atom (lt_trans (below w p) h)) (a.atom (below w p))))

theorem liftEdge_spec (w : Wide i) (p : i) :
    (post (T.restriction (below w p))).map₂Iso (liftEdge hT h a w) =
      projected a.obj (below w p) h (a.atom (lt_trans (below w p) h)) (a.atom (below w p)) := by
  let : ∀ x y, ((assemble (fun p : i => T.fiber {p.val})
    (fun p => T.restriction (below w p))).mapFunctor x y).IsEquivalence := (strict_local hT w).2
  let f := FamilyRestriction.family (fun p : i => T.restriction (below w p))
    ((S.restriction h).comp (H.obj i)) ((K.obj j).comp (T.restriction h))
  let m : f.obj ((H.edge h).hom ≫ postTrans (T.restriction h) (a.obj j)) ≅
      f.obj (preTrans (S.restriction h) (a.obj i) ≫ (K.edge h).hom) :=
    Pi.isoMk (fun p => projected a.obj (below w p) h
      (a.atom (lt_trans (below w p) h)) (a.atom (below w p)))
  apply Iso.ext
  exact congrFun (f.map_preimage m.hom) p
end AtomicMapping

namespace AtomicMapping
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram IndexedMapping
open IndexedMap IndexedMapTriple IndexedMapComposition IndexedSquare
open SquareKit.PseudofunctorMapping SquareKit.PseudofunctorPostcomposition
open FiniteHigherCell SquareCoherence Precompose IndexedProduct
open scoped Pseudofunctor.StrongTrans
variable {α : Type} {S T : Diagram (Finset α)}
  (hT : IndexedCompletionUnit.Effective T)
  {H K J : IndexedMapTriple.Map S T}
  {i j k : Finset α} (h : i < j) (q : j < k)

variable (a : Legs H K)
theorem wide_of_gt {p : α} (l : ({p} : Finset α) < j) : Wide j := by
  intro u e
  subst j
  have t : p = u := Finset.mem_singleton.mp (l.le (Finset.mem_singleton_self p))
  subst p
  exact lt_irrefl _ l

def fromEq (p : α) (e : i = {p}) : Square a.obj h := by
  subst i
  exact a.atom h

theorem fromEq_atom {p : α} (l : ({p} : Finset α) < j) (u : α) (e : ({p} : Finset α) = {u}) :
    fromEq l a u e = a.atom l := by
  have hp : p = u := Finset.singleton_injective e
  subst u
  rfl

def thinEdge (n : ¬ Wide i) : Square a.obj h := by
  have t : ∃ p, i = {p} := by simpa [Wide] using n
  exact fromEq h a _ t.choose_spec

def core : IndexedMapping.ArrowCore H K where
  obj := a.obj
  edge {i j} h := by
    classical
    exact if w : Wide i then liftEdge hT h a w else thinEdge h a w

theorem core_atom {p : α} (l : ({p} : Finset α) < j) : (core hT a).edge l = a.atom l := by
  have n : ¬ Wide ({p} : Finset α) := fun t => t p rfl
  unfold core
  dsimp
  rw [dite_eq_right n]
  unfold thinEdge
  exact fromEq_atom _ _ _ _

theorem atomic : AtomicPairs (core hT a) := by
  intro p i j l h x
  have w := wide_of_gt l
  let t : i := ⟨p, l.le (Finset.mem_singleton_self p)⟩
  have he : (core hT a).edge h = liftEdge hT h a w := by
    dsimp [core]
    rw [dite_eq_left w]
  unfold PairLaw pathSquare
  rw [core_atom, core_atom, he]
  have pr := projected_law a.obj l h (a.atom (lt_trans l h)) (a.atom l) _
    (liftEdge_spec hT h a w t) x
  erw [pr, paste_remainder]
  exact face_law _ _ _ _ _

def extend : IndexedMapping.Arrow H K where
  toArrowCore := core hT a
  pair h q x := (pair_cube_iff _ _ _ _ _ _ _).mp
    (all_pairs hT h q (core hT a) (atomic hT a) x)
end AtomicMapping

namespace AtomicMapping
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram IndexedMapping
open IndexedMap IndexedMapTriple IndexedMapComposition IndexedSquare
open SquareKit.PseudofunctorMapping SquareKit.PseudofunctorPostcomposition
open FiniteHigherCell SquareCoherence Precompose IndexedProduct
open scoped Pseudofunctor.StrongTrans
variable {α : Type} {S T : Diagram (Finset α)}
  (hT : IndexedCompletionUnit.Effective T)
  {H K J : IndexedMapTriple.Map S T}
  {i j k : Finset α} (h : i < j) (q : j < k)

abbrev AtomArrow (H K : IndexedMapTriple.Map S T) :=
  ∀ p : α, H.obj {p} ⟶ K.obj {p}

def test (H K : IndexedMapTriple.Map S T) (w : Wide i) :=
  FamilyRestriction.family (fun p : i => T.restriction (below w p)) (H.obj i) (K.obj i) ⋙
    Functor.pi (fun p : i => HomWhiskering.left (H.edge (below w p)).hom
      ((K.obj i).comp (T.restriction (below w p))))

include hT in
theorem test_local (w : Wide i) : (test H K w).IsEquivalence := by
  let : ∀ x y, ((assemble (fun p : i => T.fiber {p.val})
    (fun p => T.restriction (below w p))).mapFunctor x y).IsEquivalence := (strict_local hT w).2
  unfold test
  infer_instance

/-- Evaluation on singletons, retaining both transformations and modifications. -/
def atomHom (H K : IndexedMapTriple.Map S T) : (H ⟶ K) ⥤ AtomArrow H K where
  obj a p := a.obj {p}
  map m p := m.obj {p}
  map_id _ := rfl
  map_comp _ _ := rfl

def requested (w : Wide i) (b : AtomArrow H K) (p : i) :=
  preTrans (S.restriction (below w p)) (b p.val) ≫ (K.edge (below w p)).hom

def wideObj (w : Wide i) (b : AtomArrow H K) : H.obj i ⟶ K.obj i := by
  let := test_local (H := H) (K := K) hT w
  exact (test H K w).objPreimage (requested w b)

def wideLeg (w : Wide i) (b : AtomArrow H K) (p : i) :
    (H.edge (below w p)).hom ≫ postTrans (T.restriction (below w p)) (wideObj hT w b) ≅
      requested w b p := by
  let := test_local (H := H) (K := K) hT w
  exact Pi.isoApp ((test H K w).objObjPreimageIso (requested w b)) p
end AtomicMapping

namespace AtomicMapping
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram IndexedMapping
open IndexedMap IndexedMapTriple IndexedMapComposition IndexedSquare
open SquareKit.PseudofunctorMapping SquareKit.PseudofunctorPostcomposition
open FiniteHigherCell SquareCoherence Precompose IndexedProduct
open scoped Pseudofunctor.StrongTrans
variable {α : Type} {S T : Diagram (Finset α)}
  (hT : IndexedCompletionUnit.Effective T)
  {H K J : IndexedMapTriple.Map S T}
  {i j k : Finset α} (h : i < j) (q : j < k)
def fill {V : Finset α → Type} (a : ∀ p : α, V {p}) (b : ∀ i, Wide i → V i)
    (i : Finset α) : V i := by
  classical
  exact if w : Wide i then b i w else
    let e : ∃ p, i = {p} := by simpa [Wide] using w
    e.choose_spec.symm ▸ a e.choose

theorem fill_single {V : Finset α → Type} (a : ∀ p : α, V {p}) (b : ∀ i, Wide i → V i)
    (p : α) : fill a b {p} = a p := by
  have n : ¬ Wide ({p} : Finset α) := fun t => t p rfl
  unfold fill
  rw [dite_eq_right n]
  have aux (q : α) (e : ({p} : Finset α) = {q}) :
      (e.symm ▸ a q : V {p}) = a p := by
    have hp := Finset.singleton_injective e
    subst q
    rfl
  have e : ∃ q : α, ({p} : Finset α) = {q} := ⟨p,rfl⟩
  exact aux e.choose e.choose_spec

theorem fill_wide {V : Finset α → Type} (a : ∀ p : α, V {p}) (b : ∀ i, Wide i → V i)
    (w : Wide i) : fill a b i = b i w := by unfold fill; rw [dite_eq_left w]

def liftObj (a : AtomArrow H K) : Component H K :=
  fill (V := fun i => H.obj i ⟶ K.obj i) a (fun _ w => wideObj hT w a)

def liftLegs (a : AtomArrow H K) : Legs H K where
  obj := liftObj hT a
  atom {p j} h := by
    have w := wide_of_gt h
    unfold Square liftObj
    rw [fill_single, fill_wide _ _ w]
    exact wideLeg hT w a ⟨p, h.le (Finset.mem_singleton_self p)⟩

def liftArrow (a : AtomArrow H K) := extend hT (liftLegs hT a)

theorem restrict_lift (a : AtomArrow H K) : (atomHom H K).obj (liftArrow hT a) = a :=
  funext (fun p => fill_single (V := fun i => H.obj i ⟶ K.obj i) a (fun _ w => wideObj hT w a) p)
end AtomicMapping

end SquareKit.FiniteOverlap
