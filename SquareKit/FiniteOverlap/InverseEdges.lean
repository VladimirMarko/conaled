import SquareKit.PseudofunctorInverse
import SquareKit.FiniteOverlap.Effectivity
import SquareKit.FiniteOverlap.Reflection

/-! Lifting inverse components and edges through the unit. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section
namespace SquareKit.FiniteOverlap

namespace LocalInverseRecovery
open CategoryTheory Bicategory SquareKit HigherCategory
open PseudofunctorMapping PseudofunctorPostcomposition PseudofunctorComposition
open scoped Pseudofunctor.StrongTrans
variable {A B : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B]
  (R : Pseudofunctor A B) [∀ a b, (R.toPrelaxFunctor.mapFunctor a b).IsEquivalence]
  (Q : Pseudofunctor B A) (ε : Bicategory.Equivalence (Q.comp R) (Pseudofunctor.id B))

def recovery : Bicategory.Equivalence (R.comp Q) (Pseudofunctor.id A) := by
  apply Biequivalence.reflectObjectEquivalence (post R)
    (fun F G => PostCompositionLift.postHom_isEquivalence (S := R) (F := F) (G := G))
  have e := Biequivalence.mapEquivalence (pre R) ε
  change Bicategory.Equivalence (R.comp (Q.comp R)) (R.comp (Pseudofunctor.id B)) at e
  change Bicategory.Equivalence ((R.comp Q).comp R) ((Pseudofunctor.id A).comp R)
  simpa only [comp_assoc, comp_id, id_comp] using e

end LocalInverseRecovery

namespace DescentLocalInverse
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram
open scoped Pseudofunctor.StrongTrans
variable {α : Type} (T : Diagram (Finset α))
  (hT : IndexedCompletionUnit.Effective T) (U : Finset α)

def chosenObject (x : (IndexedCompletionUnit.completion T).fiber U) : T.fiber U :=
  Classical.choose ((hT U).1 x)

def chosenEquivalence (x : (IndexedCompletionUnit.completion T).fiber U) :
    Bicategory.Equivalence ((IndexedCompletionUnit.unit T).obj U |>.obj (chosenObject T hT U x)) x :=
  Classical.choice (Classical.choose_spec ((hT U).1 x))

def inverse : Pseudofunctor ((IndexedCompletionUnit.completion T).fiber U) (T.fiber U) := by
  letI := (hT U).2
  exact PseudofunctorInverse.inverse ((IndexedCompletionUnit.unit T).obj U)
    (chosenObject T hT U) (chosenEquivalence T hT U)

def counit : Bicategory.Equivalence
    ((inverse T hT U).comp ((IndexedCompletionUnit.unit T).obj U)) (Pseudofunctor.id _) := by
  letI := (hT U).2
  exact PseudofunctorInverse.counitEquivalence ((IndexedCompletionUnit.unit T).obj U)
    (chosenObject T hT U) (chosenEquivalence T hT U)

def recovery : Bicategory.Equivalence
    (((IndexedCompletionUnit.unit T).obj U).comp (inverse T hT U)) (Pseudofunctor.id _) := by
  letI := (hT U).2
  exact LocalInverseRecovery.recovery _ _ (counit T hT U)

end DescentLocalInverse

namespace LocalInverseEdge
open CategoryTheory Bicategory SquareKit HigherCategory
open PseudofunctorMapping PseudofunctorPostcomposition PseudofunctorComposition
open scoped Pseudofunctor.StrongTrans
variable {A B C D : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B]
  [Bicategory.{0,0} C] [Bicategory.{0,0} D]
  (R : Pseudofunctor A B) (S : Pseudofunctor C D)
  (Q : Pseudofunctor B A) (P : Pseudofunctor D C)
  (ε : Bicategory.Equivalence (Q.comp R) (Pseudofunctor.id B))
  (δ : Bicategory.Equivalence (P.comp S) (Pseudofunctor.id D))
  (t : Pseudofunctor C A) (a : Pseudofunctor D B)
  (e : Bicategory.Equivalence (t.comp R) (S.comp a))

def leftComparison := PairCancellation.moveEquivalence (comp_assoc a Q R).symm (comp_id a) rfl rfl
  (Biequivalence.mapEquivalence (pre a) ε)

def rightComparison := Biequivalence.equivalenceComp
  (PairCancellation.moveEquivalence (comp_assoc P t R).symm (comp_assoc P S a).symm rfl rfl
    (Biequivalence.mapEquivalence (pre P) e))
  (PairCancellation.moveEquivalence rfl (id_comp a) rfl rfl
    (Biequivalence.mapEquivalence (post a) δ))

def comparison : Bicategory.Equivalence ((a.comp Q).comp R) ((P.comp t).comp R) :=
  Biequivalence.equivalenceComp (leftComparison R Q ε a)
    (Biequivalence.equivalenceSymm (rightComparison R S P δ t a e))

variable [∀ x y, (R.toPrelaxFunctor.mapFunctor x y).IsEquivalence]
def edge : Bicategory.Equivalence (a.comp Q) (P.comp t) :=
  Biequivalence.reflectObjectEquivalence (post R)
    (fun F G => PostCompositionLift.postHom_isEquivalence (S := R) (F := F) (G := G))
    (comparison R S Q P ε δ t a e)

def edgeComparison : postTrans R (edge R S Q P ε δ t a e).hom ≅
    (comparison R S Q P ε δ t a e).hom :=
  (postHom R (a.comp Q) (P.comp t)).objObjPreimageIso (comparison R S Q P ε δ t a e).hom

end LocalInverseEdge

namespace DescentLocalInverse
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram
open PseudofunctorPostcomposition
open scoped Pseudofunctor.StrongTrans
variable {α : Type} (T : Diagram (Finset α))
  (hT : IndexedCompletionUnit.Effective T)
  {V U : Finset α} (h : V < U)

def edge : Bicategory.Equivalence
    (((IndexedCompletionUnit.completion T).restriction h).comp (inverse T hT V))
    ((inverse T hT U).comp (T.restriction h)) := by
  letI := (hT V).2
  exact LocalInverseEdge.edge ((IndexedCompletionUnit.unit T).obj V)
    ((IndexedCompletionUnit.unit T).obj U) (inverse T hT V) (inverse T hT U)
    (counit T hT V) (counit T hT U) (T.restriction h)
    ((IndexedCompletionUnit.completion T).restriction h) ((IndexedCompletionUnit.unit T).edge h)

def raw : IndexedMap.RawMap (IndexedCompletionUnit.completion T).toCore T.toCore where
  obj := inverse T hT
  edge := edge T hT

def edgeComparison : postTrans ((IndexedCompletionUnit.unit T).obj V) (edge T hT h).hom ≅
    (LocalInverseEdge.comparison ((IndexedCompletionUnit.unit T).obj V)
      ((IndexedCompletionUnit.unit T).obj U) (inverse T hT V) (inverse T hT U)
      (counit T hT V) (counit T hT U) (T.restriction h)
      ((IndexedCompletionUnit.completion T).restriction h) ((IndexedCompletionUnit.unit T).edge h)).hom := by
  letI := (hT V).2
  exact LocalInverseEdge.edgeComparison _ _ _ _ _ _ _ _ _

end DescentLocalInverse

namespace LocalInverseEdge
open CategoryTheory Bicategory SquareKit HigherCategory
open PseudofunctorMapping PseudofunctorPostcomposition PseudofunctorComposition
open GlobalPair FiniteHigherMapComposition
open scoped Pseudofunctor.StrongTrans
variable {A B C D : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B]
  [Bicategory.{0,0} C] [Bicategory.{0,0} D]
  (R : Pseudofunctor A B) (S : Pseudofunctor C D)
  (Q : Pseudofunctor B A) (P : Pseudofunctor D C)
  (ε : Bicategory.Equivalence (Q.comp R) (Pseudofunctor.id B))
  (δ : Bicategory.Equivalence (P.comp S) (Pseudofunctor.id D))
  (t : Pseudofunctor C A) (a : Pseudofunctor D B)
  (e : Bicategory.Equivalence (t.comp R) (S.comp a))

def lower := rebase (preTrans a ε.hom) rfl (comp_id a) rfl rfl
def upper := rebase (postTrans a δ.hom) rfl (id_comp a) rfl rfl

theorem left_hom : (leftComparison R Q ε a).hom =
    rebase (preTrans a ε.hom) (comp_assoc a Q R).symm (comp_id a) rfl rfl := by
  unfold leftComparison
  rw [PairCancellation.move_hom]
  rfl

theorem right_hom : (rightComparison R S P δ t a e).hom =
    rebase (preTrans P e.hom) (comp_assoc P t R).symm (comp_assoc P S a).symm rfl rfl ≫
      upper S P δ a := by
  unfold rightComparison
  change (PairCancellation.moveEquivalence _ _ _ _ _).hom ≫
    (PairCancellation.moveEquivalence _ _ _ _ _).hom = _
  rw [PairCancellation.move_hom, PairCancellation.move_hom]
  rfl
variable [∀ x y, (R.toPrelaxFunctor.mapFunctor x y).IsEquivalence]

def triangle : postTrans R (edge R S Q P ε δ t a e).hom ≫ (rightComparison R S P δ t a e).hom ≅
    (leftComparison R Q ε a).hom :=
  whiskerRightIso (edgeComparison R S Q P ε δ t a e) _ ≪≫ (α_ _ _ _) ≪≫
    whiskerLeftIso _ (rightComparison R S P δ t a e).counit ≪≫ (ρ_ _)

def square : (composeComparison a t a P Q S R (edge R S Q P ε δ t a e) e).hom ≫
    upper S P δ a ≅ lower R Q ε a := by
  let n := rebaseIso (comp_assoc a Q R) rfl rfl rfl (triangle R S Q P ε δ t a e)
  refine whiskerRightIso (edgeNormalization a t a P Q S R (edge R S Q P ε δ t a e) e) _ ≪≫
    (α_ _ _ _) ≪≫ ?_ ≪≫ n ≪≫ ?_
  · rw [right_hom]
    exact Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) (by
      intro x y f
      dsimp [normalizedEdge, rebase, ConstantIndexedCone.rebase]
      simp)
  · rw [left_hom]
    exact eqToIso (rebase_rebase _ _ _ _ _ _ _ _ _)

end LocalInverseEdge

end SquareKit.FiniteOverlap
