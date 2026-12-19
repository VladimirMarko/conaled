import SquareKit.FiniteOverlap.Refinement
import Examples.FiniteOverlap

/-! Transport through a second presentation of the marked four-open diagram. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.FiniteOverlap.RefinementTests
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram IndexedMapping
open IndexedDiagram.Control NaturalQuad.Control IndexedCompletionUnit AtomicMapping
open scoped Pseudofunctor.StrongTrans
open Refinement OverlapControl Precompose

def first := atUnit F
def nextStage := completed first
def twice := chain first nextStage

theorem source_incomplete : ¬ GeneralSieveRestriction.AllCoverDescent F := ineffective

theorem changed : IsBiequivalence
    (precompose (T := completion F) (IndexedSquare.compose R (liftFamily R))) :=
  invariant twice (completion_effective F)

def inverse := inverseCompletion first
def turn := (precompose (T := completion F) inverse).mapFunctor H H

theorem transported : turn.map cell ≠ 𝟙 (turn.obj a) := by
  let : turn.IsEquivalence := local_maps (Refinement.reverse first) (completion_effective F) H H
  intro e
  exact distinct (turn.map_injective (e.trans (turn.map_id a).symm))


theorem recovered :
    let : turn.IsEquivalence := local_maps (Refinement.reverse first) (completion_effective F) H H
    turn.preimage (turn.map cell) = cell := by
  let : turn.IsEquivalence := local_maps (Refinement.reverse first) (completion_effective F) H H
  exact Functor.preimage_map _

theorem no_collapse {A : Type*} (E : (turn.obj a ⟶ turn.obj a) → A)
    [Subsingleton A] : ¬ Function.Injective E :=
  fun h => transported (h (Subsingleton.elim _ _))

theorem round : Nonempty (Bicategory.Equivalence
    (IndexedSquare.compose (liftFamily R) inverse) H) := Refinement.left first

theorem around : Nonempty (Bicategory.Equivalence
    (IndexedSquare.compose inverse (liftFamily R)) (IndexedIdentity.identity (completion (completion F)))) :=
  Refinement.right first

open OverlapCompositor Examples.FiniteHigherCompletion.WeakMap
def raised (L : Pseudofunctor Source Target) :=
  IndexedSquare.compose (OverlapCompositor.family L) (liftFamily R)

open IndexedProduct PseudofunctorMapping PseudofunctorPostcomposition PseudofunctorComposition
def observe (U : FourOpen) (p : U) :=
  (IndexedProduct.evaluation (fun q : U => (completion F).fiber {q.val}) p).toPseudofunctor.comp
    (project F p.val)

theorem read_back (L : Pseudofunctor Source Target) (U : FourOpen) (p : U) :
    (OverlapCompositor.diagonal U).comp (((raised L).obj U).comp (observe U p)) = L := by
  have h : ((liftFamily R).obj U).comp (observe U p) = atPoint U p := by
    unfold observe
    rw [← comp_assoc]
    have k : ((liftFamily R).obj U).comp
        (IndexedProduct.evaluation (fun q : U => (completion F).fiber {q.val}) p).toPseudofunctor =
        (atPoint U p).comp (R.obj {p.val}) := assemble_evaluation _ _ p
    rw [k,comp_assoc,section_point]
    exact comp_id (atPoint U p)
  change (OverlapCompositor.diagonal U).comp
    ((((OverlapCompositor.family L).obj U).comp ((liftFamily R).obj U)).comp _) = _
  rw [comp_assoc ((OverlapCompositor.family L).obj U),h]
  exact atPoint_family L U p

theorem separated (U : FourOpen) (p : U)
    (a : (raised weakMap).obj U ⟶ (raised zeroMap).obj U) : False := by
  have b := preTrans (OverlapCompositor.diagonal U) (postTrans (observe U p) a)
  rw [read_back,read_back] at b
  exact no_strong_to_zero b

abbrev discretePresentation := AtomicIndexedDiagram.diagram OverlapCompositor.B

theorem discrete_restriction :
    IsBiequivalence (precompose (T := completion discretePresentation)
      (IndexedCompletionUnit.unit discretePresentation)) :=
  invariant (atUnit _) (completion_effective _)

theorem discrete_cells (U : FourOpen) (x y : (completion discretePresentation).fiber U)
    (f g : x ⟶ y) (a b : f ⟶ g) : a = b := by
  funext i j
  exact Subsingleton.elim _ _

theorem discrete_arrow (U : FourOpen) (p : U) :
    ((IndexedCompletionUnit.unit discretePresentation).obj U).map (loop U) ≠
      ((IndexedCompletionUnit.unit discretePresentation).obj U).map (𝟙 _) := by
  intro h
  have q := (unit_object_biequivalence discretePresentation (AtomicGeneralDescent.diagram_allCoverDescent OverlapCompositor.B) U).2
  let r := ((IndexedCompletionUnit.unit discretePresentation).obj U).mapFunctor (fun _ => point) (fun _ => point)
  let : r.IsEquivalence := q _ _
  have z : loop U ⟶ 𝟙 _ := r.preimage (eqToHom h)
  have k : generator ⟶ 𝟙 point := z p
  have e := Discrete.eq_of_hom k
  exact (by decide : (Multiplicative.ofAdd 1 : Examples.FiniteHigherCompletion.WeakMap.G) ≠ 1) e

theorem marked_cover : overlap ≠ 1 ∧ ¬ GeneralSieveRestriction.AllCoverDescent F :=
  ⟨overlap_observed,source_incomplete⟩

def restore := reverseRecovery twice (completion_effective F) inverse

def unitRoute := unitComparison R
def twoChanges := consecutive (liftFamily R) inverse H (completion_effective F)

theorem unit_test (i : Fin 4) :
    (precompose (T := completion F) (IndexedSquare.compose R (liftFamily R))).comp
      (IndexedMapping.evaluate {i}) =
    (precompose (T := completion F) (IndexedSquare.compose R
      (IndexedCompletionUnit.unit (completion F)))).comp (IndexedMapping.evaluate {i}) :=
  unit_square R i

def directRoute (i : FourOpen) :=
  ((precompose (IndexedSquare.compose (liftFamily R) inverse)).mapFunctor H H ⋙
    (IndexedMapping.evaluate i).mapFunctor _ _) ⋙
    StrictPre.changeBase (comp_assoc ((liftFamily R).obj i) (inverse.obj i) (H.obj i))
      (comp_assoc ((liftFamily R).obj i) (inverse.obj i) (H.obj i)) rfl rfl

def stagedRoute (i : FourOpen) :=
  (turn ⋙ (precompose (liftFamily R)).mapFunctor ((precompose inverse).obj H)
    ((precompose inverse).obj H)) ⋙ (IndexedMapping.evaluate i).mapFunctor _ _

theorem marked_routes (i : FourOpen) :
    (stagedRoute i).map cell = (directRoute i).map cell := by
  have e : stagedRoute i = directRoute i := successive (liftFamily R) inverse H H i
  have compare {A B : Type} [Category.{0} A] [Category.{0} B] {x y : A} (f : x ⟶ y)
      {L M : A ⥤ B} (h : L = M) : HEq (L.map f) (M.map f) := by subst M; rfl
  exact eq_of_heq (compare cell e)
end SquareKit.FiniteOverlap.RefinementTests
