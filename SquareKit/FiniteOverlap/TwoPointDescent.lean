import SquareKit.FiniteOverlap.TwoPoint
import SquareKit.FiniteOverlap.Universal

/-! The original two-point descent hypotheses imply local effectivity. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section
namespace SquareKit.FiniteOverlap

namespace TwoFactor
open CategoryTheory Bicategory SquareKit HigherCategory IndexedProduct PseudofunctorMapping
variable {I : Type} (B : I → Type) [∀ i, Bicategory.{0,0} (B i)] (u v : I)
  (ne : u ≠ v) (both : ∀ i, i = u ∨ i = v)

def split := pair (IndexedProduct.evaluation B u).toPseudofunctor
  (IndexedProduct.evaluation B v).toPseudofunctor

def vector {C : I → Type} (x : C u) (y : C v) (i : I) : C i := by
  classical
  by_cases e : i = u
  · subst i; exact x
  · have := (both i).resolve_left e; subst i; exact y

include ne both in
theorem choose {C : I → Type} (x : C u) (y : C v) :
    ∃ a : ∀ i, C i, a u = x ∧ a v = y := by
  refine ⟨vector u v both x y, ?_, ?_⟩
  · simp [vector]
  · simp [vector, Ne.symm ne]

include ne both in
theorem split_equivalence : IsBiequivalence (split B u v) := by
  constructor
  · rintro ⟨x,y⟩
    obtain ⟨a,h,k⟩ := choose (C := B) u v ne both x y
    subst x y
    exact ⟨a, ⟨Bicategory.Equivalence.id _⟩⟩
  intro a b
  constructor
  · constructor
    intro f g m n e
    funext i
    rcases both i with rfl|rfl
    · exact congrArg Prod.fst e
    · exact congrArg Prod.snd e
  · constructor
    intro f g m
    obtain ⟨t,h,k⟩ := choose (C := fun i => f i ⟶ g i) u v ne both m.1 m.2
    exact ⟨t, Prod.ext h k⟩
  · constructor
    intro f
    obtain ⟨t,h,k⟩ := choose (C := fun i => a i ⟶ b i) u v ne both f.1 f.2
    exact ⟨t, ⟨eqToIso (Prod.ext h k)⟩⟩
end TwoFactor

namespace TwoFactor
open CategoryTheory Bicategory SquareKit HigherCategory IndexedProduct PseudofunctorMapping
variable {I : Type} (B : I → Type) [∀ i, Bicategory.{0,0} (B i)] (u v : I)
  (ne : u ≠ v) (both : ∀ i, i = u ∨ i = v)

theorem singleton [Subsingleton I] :
    IsBiequivalence (IndexedProduct.evaluation B u).toPseudofunctor := by
  have pick {C : I → Type} (x : C u) : ∃ a : ∀ i, C i, a u = x :=
    ⟨fun i => (Subsingleton.elim u i) ▸ x, rfl⟩
  constructor
  · intro x
    obtain ⟨a,rfl⟩ := pick (C := B) x
    exact ⟨a, ⟨Bicategory.Equivalence.id _⟩⟩
  intro a b
  constructor
  · constructor
    intro f g m n e
    funext i
    obtain rfl := Subsingleton.elim u i
    exact e
  · constructor
    intro f g m
    exact pick (C := fun i => f i ⟶ g i) m
  · constructor
    intro m
    obtain ⟨t,h⟩ := pick (C := fun i => a i ⟶ b i) m
    exact ⟨t, ⟨eqToIso h⟩⟩

open ContractibleBicategory
theorem empty [IsEmpty I] : IsBiequivalence (toTerminal (C := ∀ i, B i)) := by
  constructor
  · intro x
    refine ⟨fun i => isEmptyElim i, ⟨FiniteHigherCompletion.equalityEquivalence ?_⟩⟩
    exact Subsingleton.elim _ _
  intro a b
  constructor
  · constructor
    intro f g m n e
    funext i
    exact isEmptyElim i
  · constructor
    intro f g m
    exact ⟨fun i => isEmptyElim i, Subsingleton.elim _ _⟩
  · constructor
    intro m
    exact ⟨fun i => isEmptyElim i, ⟨eqToIso (Subsingleton.elim _ _)⟩⟩
end TwoFactor

namespace IndexedDiagram.TwoPoint
open CategoryTheory Bicategory SquareKit HigherCategory FiniteHigherDescent PseudofunctorMapping
open ContractibleBicategory IndexedCompletionUnit IndexedProduct Biequivalence
open scoped Pseudofunctor.StrongTrans
variable (T : FullDiagram.{0,0,0})
abbrev topOpen : Open := {false,true}
abbrev l : topOpen := ⟨false, by decide⟩
abbrev r : topOpen := ⟨true, by decide⟩

abbrev points (i : Open) := fun p : i => (ofOld T).fiber {p.val}

theorem split_top : ((IndexedCompletionUnit.unit (ofOld T)).obj topOpen).comp
    (TwoFactor.split (points T topOpen) l r) = pair T.rL T.rR := by
  unfold TwoFactor.split
  rw [SieveCone.comp_pair]
  change pair ((AtomicCover.atomicRestriction topOpen (ofOld T)).comp _)
    ((AtomicCover.atomicRestriction topOpen (ofOld T)).comp _) = _
  unfold AtomicCover.atomicRestriction
  rw [assemble_evaluation, assemble_evaluation,
    ClosedRestriction.vertexPseudo_lt _ _ _ _ (show ({false} : Open) < topOpen by decide),
    ClosedRestriction.vertexPseudo_lt _ _ _ _ (show ({true} : Open) < topOpen by decide)]
  rfl

theorem single (p : Bool) : IsBiequivalence ((IndexedCompletionUnit.unit (ofOld T)).obj {p}) := by
  apply of_comp_right _ (IndexedProduct.evaluation (points T {p}) ⟨p, by simp⟩).toPseudofunctor
  · change IsBiequivalence ((AtomicCover.atomicRestriction {p} (ofOld T)).comp _)
    unfold AtomicCover.atomicRestriction
    rw [assemble_evaluation, ClosedRestriction.vertexPseudo_self]
    exact Biequivalence.id
  · exact TwoFactor.singleton (points T {p}) ⟨p, by simp⟩

theorem of_stack (d : IsStackOnAllCoveringSieves T) : Effective (ofOld T) := by
  have h := (stack_criterion T).mp ((allCoveringSieves_iff T).mp d)
  intro U
  induction U using casesOpen
  · apply of_comp_right _ (toTerminal (C := ∀ p, points T ∅ p)) _ (TwoFactor.empty _)
    exact h.1
  · exact single T false
  · exact single T true
  · apply of_comp_right _ (TwoFactor.split (points T topOpen) l r)
    · rw [split_top]; exact h.2
    · exact TwoFactor.split_equivalence _ _ _ (by decide) (by decide)
end IndexedDiagram.TwoPoint

namespace IndexedMap.TwoPoint
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram.TwoPoint
open scoped Pseudofunctor.StrongTrans
open IndexedDiagram
variable {F T : Diagram Open}
variable {H K : Maps F T}

open AtomicMapping FiniteHigherAtomicMapping IndexedCompletionUnit
open FiniteHigherDescent ContractibleBicategory PseudofunctorMapping
variable (D : FullDiagram.{0,0,0}) (d : IsStackOnAllCoveringSieves D)

theorem local_forget (H K : Maps F (ofOld D)) (d : IsStackOnAllCoveringSieves D) :
    ((forget F (ofOld D)).mapFunctor H K).IsEquivalence := by
  have h := (stack_criterion D).mp ((allCoveringSieves_iff D).mp d)
  have := arrows_of_terminal_hom_equivalence (toTerminal (C := D.empty)) h.1.2
  let := cellsOfTerminalHomEquivalence (toTerminal (C := D.empty)) h.1.2
  have := h.2.2
  let A := (forget F (ofOld D)).mapFunctor H K
  let B := FiniteHigherAtomicMapping.forgetHom (F := toOld F) (T := D) (old H) (old K)
  let C := fun p : Bool => Pseudofunctor (F.fiber {p}) ((ofOld D).fiber {p})
  let R := TwoFactor.split C false true
  let : (R.mapFunctor (fun p => H.obj {p}) (fun p => K.obj {p})).IsEquivalence :=
    (TwoFactor.split_equivalence C false true (by decide) (by decide)).2 _ _
  let := atom_local (of_stack D d) H K
  let : B.IsEquivalence := inferInstanceAs (FiniteHigherAtomicMapping.forgetHom (F := toOld F)
    (T := D) (old H) (old K)).IsEquivalence
  let : (A ⋙ B).IsEquivalence := inferInstanceAs (atomHom H K ⋙
    R.mapFunctor (fun p => H.obj {p}) (fun p => K.obj {p})).IsEquivalence
  exact Functor.isEquivalence_of_comp_right A B

include d in
theorem old_mapping (S : FullDiagram.{0,0,0}) :
    IsBiequivalence (forget (ofOld S) (ofOld D)) := by
  refine ⟨?_, fun H K => local_forget D H K d⟩
  intro M
  exact ⟨IndexedMapTriple.TwoPoint.ofOldMap (F := S) (T := D) M,
    ⟨Bicategory.Equivalence.id _⟩⟩
end IndexedMap.TwoPoint

end SquareKit.FiniteOverlap
