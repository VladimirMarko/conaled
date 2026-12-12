import SquareKit.FiniteOverlap.Recovery
import SquareKit.FiniteOverlap.TwoPointDescent

/-! Comparison of the actual units and precomposition pseudofunctors. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section
namespace SquareKit.FiniteOverlap

namespace IndexedMap.TwoPoint
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram.TwoPoint
open scoped Pseudofunctor.StrongTrans
open AtomicMapping IndexedCompletionUnit PseudofunctorComposition
open Biequivalence IndexedSquare IndexedMapTriple.TwoPoint Precompose
open FiniteHigherDescent FiniteHigherCompletionDescent
variable (S T : FullDiagram.{0,0,0})
abbrev presented (S : FullDiagram.{0,0,0}) := ofOld (FiniteHigherCompletion.completion S)

def oldUnit := ofOldMap (FiniteHigherCompletion.unit S)

def point (p : Bool) :
    Pseudofunctor ((presented S).fiber {p}) ((ofOld S).fiber {p}) := by
  cases p <;> exact Pseudofunctor.id _

def compare : Maps (presented S) (completion (ofOld S)) :=
  IndexedSquare.compose (IndexedCompletionUnit.unit (presented S))
    (AtomicFamily.family (point S))

theorem general_project {A D : IndexedDiagram.Diagram Open}
    (L : ∀ p : Bool, Pseudofunctor (A.fiber {p}) (D.fiber {p})) (p : Bool) :
    ((IndexedSquare.compose (IndexedCompletionUnit.unit A)
        (AtomicFamily.family L)).obj {p}).comp (project D p) = L p := by
  let M := AtomicFamily.family L
  change (((IndexedCompletionUnit.unit A).obj {p}).comp (M.obj {p})).comp (project D p) = _
  have e : (M.obj {p}).comp (project D p) = (project A p).comp (L p) :=
    IndexedProduct.assemble_evaluation _ _ (⟨p, by simp⟩ : ({p} : Open))
  rw [comp_assoc, e, ← comp_assoc, section_point, id_comp]

theorem compare_project (p : Bool) :
    ((compare S).obj {p}).comp (project (ofOld S) p) = point S p :=
  general_project (A := presented S) (D := ofOld S) (point S) p

theorem compare_atom (p : Bool) :
    (compare S).obj {p} = (point S p).comp ((IndexedCompletionUnit.unit (ofOld S)).obj {p}) := by
  rw [← compare_project, comp_assoc, retract_point, comp_id]

theorem unit_atom (p : Bool) :
    (IndexedSquare.compose (oldUnit S) (compare S)).obj {p} =
      (IndexedCompletionUnit.unit (ofOld S)).obj {p} := by
  change ((oldUnit S).obj {p}).comp ((compare S).obj {p}) = _
  rw [compare_atom, ← comp_assoc]
  have e : ((oldUnit S).obj {p}).comp (point S p) = Pseudofunctor.id _ := by
    cases p <;> exact id_comp (Pseudofunctor.id _)
  rw [e, id_comp]

def unitComparison : Bicategory.Equivalence (IndexedSquare.compose (oldUnit S) (compare S))
    (IndexedCompletionUnit.unit (ofOld S)) :=
  AtomicMapping.recover (completion_effective _) (fun p =>
    FiniteHigherCompletion.equalityEquivalence (unit_atom S p))

def reverse := extension (of_stack _ (completion_allCoveringSieves S)) (oldUnit S)
def reverseUnit : Bicategory.Equivalence
    (IndexedSquare.compose (IndexedCompletionUnit.unit (ofOld S)) (reverse S)) (oldUnit S) :=
  extensionRecovery (of_stack _ (completion_allCoveringSieves S)) (oldUnit S)
end IndexedMap.TwoPoint

namespace IndexedMap.TwoPoint
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram.TwoPoint
open scoped Pseudofunctor.StrongTrans
open AtomicMapping IndexedCompletionUnit PseudofunctorComposition
open Biequivalence IndexedSquare IndexedMapTriple.TwoPoint Precompose
open FiniteHigherDescent FiniteHigherCompletionDescent
variable (S T : FullDiagram.{0,0,0})
open PseudofunctorMapping FiniteHigherAtomicMapping FiniteHigherUniversal
open IndexedMapping
variable (d : IsStackOnAllCoveringSieves T)

theorem original_atoms :
    (precomposeStackUnit S T d).comp (forgetAtoms S T) =
      forgetAtoms (FiniteHigherCompletion.completion S) T := by
  apply PseudofunctorCoherence.ext
    (F := (precomposeStackUnit S T d).comp (forgetAtoms S T))
    (G := forgetAtoms (FiniteHigherCompletion.completion S) T) rfl
  · apply heq_of_eq
    funext x
    apply Iso.ext
    exact Category.id_comp _
  · apply heq_of_eq
    funext x y z a b
    apply Iso.ext
    exact Category.id_comp _

theorem forget_atoms :
    (forget (ofOld S) (ofOld T)).comp (forgetAtoms S T) =
      pair (IndexedMapping.evaluate (F := ofOld S) (T := ofOld T) {false}) (IndexedMapping.evaluate (F := ofOld S) (T := ofOld T) {true}) := by
  apply PseudofunctorCoherence.ext
    (F := (forget (ofOld S) (ofOld T)).comp (forgetAtoms S T))
    (G := pair (IndexedMapping.evaluate (F := ofOld S) (T := ofOld T) {false}) (IndexedMapping.evaluate (F := ofOld S) (T := ofOld T) {true})) rfl
  · apply heq_of_eq
    funext x
    apply Iso.ext
    exact Category.id_comp _
  · apply heq_of_eq
    funext x y z a b
    apply Iso.ext
    exact Category.id_comp _
end IndexedMap.TwoPoint

namespace IndexedMap.TwoPoint
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram.TwoPoint
open scoped Pseudofunctor.StrongTrans
open AtomicMapping IndexedCompletionUnit PseudofunctorComposition
open Biequivalence IndexedSquare IndexedMapTriple.TwoPoint Precompose
open FiniteHigherDescent FiniteHigherCompletionDescent
variable (S T : FullDiagram.{0,0,0})
open PseudofunctorMapping FiniteHigherAtomicMapping FiniteHigherUniversal
open IndexedMapping
variable (d : IsStackOnAllCoveringSieves T)

theorem pre_evaluate {A B C : IndexedDiagram.Diagram Open} (P : Maps A B) (i : Open) :
    (precompose (T := C) P).comp (IndexedMapping.evaluate i) =
      (IndexedMapping.evaluate (F := B) (T := C) i).comp (pre (P.obj i)) := by
  apply PseudofunctorCoherence.ext
    (F := (precompose (T := C) P).comp (IndexedMapping.evaluate i))
    (G := (IndexedMapping.evaluate (F := B) (T := C) i).comp (pre (P.obj i))) rfl
  · apply heq_of_eq
    funext x
    apply Iso.ext
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · apply heq_of_eq
    funext x y z a b
    apply Iso.ext
    exact (Category.comp_id _).trans (Category.id_comp _).symm

def vertical := (precompose (T := ofOld T) (compare S)).comp (forget (presented S) (ofOld T))

theorem compare_left :
    (compare S).obj {false} = (IndexedCompletionUnit.unit (ofOld S)).obj {false} :=
  (compare_atom S false).trans (id_comp _)

theorem compare_right :
    (compare S).obj {true} = (IndexedCompletionUnit.unit (ofOld S)).obj {true} :=
  (compare_atom S true).trans (id_comp _)

/-- The old and new precomposition pseudofunctors agree after comparison
and evaluation on the two atoms. This equality includes both cell levels. -/
theorem square :
    ((vertical S T).comp (precomposeStackUnit S T d)).comp (forgetAtoms S T) =
    ((byUnit (ofOld S) (ofOld T)).comp (forget (ofOld S) (ofOld T))).comp (forgetAtoms S T) := by
  rw [comp_assoc, original_atoms]
  unfold vertical byUnit presented
  rw [comp_assoc, forget_atoms, comp_assoc, forget_atoms, SieveCone.comp_pair, SieveCone.comp_pair,
    pre_evaluate, pre_evaluate, pre_evaluate, pre_evaluate, compare_left, compare_right]
end IndexedMap.TwoPoint

namespace IndexedMap.TwoPoint
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram.TwoPoint
open scoped Pseudofunctor.StrongTrans
open AtomicMapping IndexedCompletionUnit PseudofunctorComposition
open Biequivalence IndexedSquare IndexedMapTriple.TwoPoint Precompose
open FiniteHigherDescent FiniteHigherCompletionDescent
variable (S T : FullDiagram.{0,0,0})
open PseudofunctorMapping FiniteHigherAtomicMapping FiniteHigherUniversal
open IndexedMapping
variable (d : IsStackOnAllCoveringSieves T)

open ContractibleBicategory
include d in
theorem old_atoms_equivalence : IsBiequivalence (forgetAtoms S T) := by
  have h := (stack_criterion T).mp ((allCoveringSieves_iff T).mp d)
  have := arrows_of_terminal_hom_equivalence (toTerminal (C := T.empty)) h.1.2
  let := cellsOfTerminalHomEquivalence (toTerminal (C := T.empty)) h.1.2
  have := h.2.2
  let q (b : T.left × T.right) : T.top := Classical.choose (h.2.1 b)
  let e (b : T.left × T.right) : Bicategory.Equivalence ((pair T.rL T.rR).obj (q b)) b :=
    Classical.choice (Classical.choose_spec (h.2.1 b))
  exact forgetAtoms_biequivalence S T (PseudofunctorInverse.inverse (pair T.rL T.rR) q e)
    (PseudofunctorInverse.counitEquivalence (pair T.rL T.rR) q e)
    (Classical.choose (h.1.1 (DoubleDelooping.point PUnit)))

include d in
theorem indexed_pre : IsBiequivalence (byUnit (ofOld S) (ofOld T)) :=
  effective_universal (of_stack T d)

include d in
theorem vertical_biequivalence : IsBiequivalence (vertical S T) := by
  apply of_comp_right _ (precomposeStackUnit S T d) _ (precomposeStackUnit_biequivalence S T d)
  apply of_comp_right _ (forgetAtoms S T) _ (old_atoms_equivalence S T d)
  rw [square]
  exact Biequivalence.comp _ _ (Biequivalence.comp _ _ (indexed_pre S T d) (old_mapping T d S))
    (old_atoms_equivalence S T d)

include d in
theorem comparison_pre : IsBiequivalence (precompose (T := ofOld T) (compare S)) :=
  of_comp_right _ (forget (presented S) (ofOld T)) (vertical_biequivalence S T d)
    (old_mapping T d _)

end IndexedMap.TwoPoint

end SquareKit.FiniteOverlap
