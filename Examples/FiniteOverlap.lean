import Examples.FiniteHigherCompletion
import Mathlib.Tactic.Abel
import SquareKit.FiniteOverlap.Comparison

/-! Four-point joint cover and separating higher cells. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section
namespace SquareKit.FiniteOverlap

namespace NaturalQuad
open CategoryTheory Bicategory SquareKit
open scoped Pseudofunctor.StrongTrans
open TripleComponent
namespace Control
abbrev G := Multiplicative (ZMod 2)
abbrev D := DoubleDelooping.Space G
abbrev ident := Pseudofunctor.id D

def comparison : Bicategory.Equivalence (ident.comp ident) ident :=
  Bicategory.Equivalence.id ident

theorem naturality_equal {P Q : Pseudofunctor D D} (a b : P ⟶ Q)
    {x y : D} (f : x ⟶ y) : (a.naturality f).hom = (b.naturality f).hom := by
  have hy : y = x := Subsingleton.elim _ _
  subst y
  have hf : f = 𝟙 x := by cases f; rfl
  subst f
  simp only [Pseudofunctor.StrongTrans.naturality_id_hom]
  rfl

def scalarMod {P Q : Pseudofunctor D D} (a b : P ⟶ Q) (g : G) : a ⟶ b where
  as.app _ := g
  as.naturality f := by
    change (show G from (b.naturality f).hom) * g = g * (show G from (a.naturality f).hom)
    rw [naturality_equal a b f]
    exact mul_comm _ _

def scalarIso {P Q : Pseudofunctor D D} (a b : P ⟶ Q) (g : G) : a ≅ b where
  hom := scalarMod a b g
  inv := scalarMod b a g⁻¹
  hom_inv_id := by ext x; change g⁻¹ * g = 1; exact inv_mul_cancel g
  inv_hom_id := by ext x; change g * g⁻¹ = 1; exact mul_inv_cancel g

def scalarData (a b c d e : G) : Data where
  A := D
  B := D
  C := D
  D := D
  E := D
  r01 := ident
  r12 := ident
  r23 := ident
  r34 := ident
  r02 := ident
  r13 := ident
  r24 := ident
  r03 := ident
  r14 := ident
  r04 := ident
  c012 := comparison
  c123 := comparison
  c234 := comparison
  c013 := comparison
  c023 := comparison
  c124 := comparison
  c134 := comparison
  c014 := comparison
  c024 := comparison
  c034 := comparison
  a0123 := scalarIso _ _ a
  a0134 := scalarIso _ _ b
  a0234 := scalarIso _ _ c
  a1234 := scalarIso _ _ d
  a0124 := scalarIso _ _ e

def marked : G := Multiplicative.ofAdd 1
def positive := scalarData marked 1 1 1 marked
def negative := scalarData marked 1 1 1 1

theorem positive_coherent : positive.components.Coherent := by
  intro x
  apply Iso.ext
  rfl

theorem positive_observed : (positive.components.a0123 (DoubleDelooping.point G)).hom ≠ 𝟙 _ := by
  change (1 * (marked * 1) : G) ≠ 1
  simp only [one_mul, mul_one]
  decide

theorem negative_incoherent : ¬ negative.components.Coherent := by
  intro h
  have he := congrArg Iso.hom (h (DoubleDelooping.point G))
  change (1 * (1 * 1) * (1 * (marked * 1)) : G) = 1 * 1 at he
  simp only [mul_one] at he
  exact (by decide : (marked : G) ≠ 1) he
end Control
end NaturalQuad
namespace IndexedDiagram.Control
open CategoryTheory Bicategory SquareKit
open scoped Pseudofunctor.StrongTrans
open NaturalQuad.Control
variable {I : Type} [PartialOrder I]

def scalarCore (a : I → I → I → I → ZMod 2) : Core I where
  fiber _ := D
  restriction _ := ident
  comparison _ _ := comparison
  associativity {i j k l} _ _ _ := scalarIso _ _ (Multiplicative.ofAdd (a i j k l))

def coboundary (b : I → I → I → ZMod 2) (i j k l : I) : ZMod 2 :=
  b j k l - b i k l + b i j l - b i j k

theorem scalarData_coherent (a b c d e : ZMod 2) (h : d + b + a = c + e) :
    (scalarData (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)
      (Multiplicative.ofAdd c) (Multiplicative.ofAdd d) (Multiplicative.ofAdd e)).components.Coherent := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;>
    first | (exfalso; revert h; decide) | (intro x; change D at x; cases x; apply Iso.ext; exact @of_decide_eq_true _ ((inferInstance : DecidableEq G) _ _) rfl)

theorem scalar_pentagon (a : I → I → I → I → ZMod 2)
    (h : ∀ i j k l m, a j k l m + a i j l m + a i j k l = a i k l m + a i j k m)
    {i j k l m : I} (hij : i < j) (hjk : j < k) (hkl : k < l) (hlm : l < m) :
    ((scalarCore a).chain I hij hjk hkl hlm).components.Coherent :=
  scalarData_coherent _ _ _ _ _ (h i j k l m)

def fromCochain (b : I → I → I → ZMod 2) : Diagram I where
  toCore := scalarCore (coboundary b)
  pentagon := scalar_pentagon _ (by intros; dsimp [coboundary]; abel)

abbrev FourOpen := Finset (Fin 4)
def triangle (U V W : FourOpen) : ZMod 2 :=
  if U = {0} ∧ V = {0,1} ∧ W = {0,1,2} then 1 else 0
def fourPoint : Diagram FourOpen := fromCochain triangle

def observed : G :=
    (fourPoint.associativity
      (show ({0} : FourOpen) < {0,1} by decide)
      (show ({0,1} : FourOpen) < {0,1,2} by decide)
      (show ({0,1,2} : FourOpen) < {0,1,2,3} by decide)).hom.as.app (DoubleDelooping.point G)

theorem nonempty_chain_observed : observed ≠ 1 := by
  change Multiplicative.ofAdd (coboundary triangle {0} {0,1} {0,1,2} {0,1,2,3}) ≠ (1 : G)
  decide
end IndexedDiagram.Control

namespace FiniteDiscreteSite
open CategoryTheory
-- Zero-based indices represent the requested points 1,2,3,4.
def first : Finset (Fin 4) := {0,1,2}
def second : Finset (Fin 4) := {0,1,3}
def third : Finset (Fin 4) := {0,2,3}
def coverSieve : Sieve (Finset.univ : Finset (Fin 4)) where
  arrows {V} _ := V ⊆ first ∨ V ⊆ second ∨ V ⊆ third
  downward_closed h g := h.elim
    (fun h => Or.inl ((leOfHom g).trans h))
    (fun h => Or.inr (h.elim (fun h => Or.inl ((leOfHom g).trans h))
      (fun h => Or.inr ((leOfHom g).trans h))))
theorem displayed_cover : coverSieve ∈ topology Finset.univ := by
  rw [cover_iff_singletons]
  intro p hp
  change {p} ⊆ first ∨ {p} ⊆ second ∨ {p} ⊆ third
  fin_cases p <;> decide
theorem triple_overlap : first ∩ second ∩ third = {0} := by decide
theorem pairwise_overlaps : first ∩ second = {0,1} ∧ first ∩ third = {0,2} ∧
    second ∩ third = {0,3} := by decide
theorem genuinely_joint : ¬ coverSieve (𝟙 (Finset.univ : Finset (Fin 4))) := by
  change ¬ (Finset.univ ⊆ first ∨ Finset.univ ⊆ second ∨ Finset.univ ⊆ third)
  decide
theorem strict_chain : ({0} : Finset (Fin 4)) ⊂ {0,1} ∧
    ({0,1} : Finset (Fin 4)) ⊂ first ∧ first ⊂ Finset.univ := by decide

end FiniteDiscreteSite

namespace AtomicDescentControls
open CategoryTheory Bicategory SquareKit HigherCategory
open NaturalQuad.Control
abbrev B (_ : Fin 4) := D
abbrev U : Finset (Fin 4) := Finset.univ

theorem joint_descent : IsBiequivalence (GeneralSieveRestriction.restriction (AtomicIndexedDiagram.diagram B) FiniteDiscreteSite.coverSieve) :=
  AtomicGeneralDescent.diagram_allCoverDescent B _ _ FiniteDiscreteSite.displayed_cover

theorem empty_descent : IsBiequivalence (GeneralSieveRestriction.restriction (AtomicIndexedDiagram.diagram B) (⊥ : Sieve (∅ : Finset (Fin 4)))) :=
  AtomicGeneralDescent.diagram_allCoverDescent B _ _ (FiniteDiscreteSite.empty_cover _)

def x : AtomicIndexedDiagram.Fiber B U := fun _ => DoubleDelooping.point G

def marked : (𝟙 x : x ⟶ x) ⟶ 𝟙 x := fun _ => Multiplicative.ofAdd (1 : ZMod 2)

theorem marked_ne_id : marked ≠ 𝟙 (𝟙 x) := by
  intro h
  have q := congrArg (fun m => m ⟨0, by decide⟩) h
  change (Multiplicative.ofAdd (1 : ZMod 2) : G) = 1 at q
  exact (by decide : (Multiplicative.ofAdd (1 : ZMod 2) : G) ≠ 1) q

def R := GeneralSieveRestriction.restriction (AtomicIndexedDiagram.diagram B) FiniteDiscreteSite.coverSieve

theorem marked_survives : R.map₂ marked ≠ 𝟙 (R.map (𝟙 x)) := by
  let F := R.toPrelaxFunctor.mapFunctor x x
  let : F.IsEquivalence := joint_descent.2 x x
  intro h
  exact marked_ne_id (F.map_injective (h.trans (R.map₂_id (𝟙 x)).symm))

theorem marked_recovered :
    let F := R.toPrelaxFunctor.mapFunctor x x
    let : F.IsEquivalence := joint_descent.2 x x
    F.preimage (F.map marked) = marked := by
  dsimp only
  let : (R.toPrelaxFunctor.mapFunctor x x).IsEquivalence := joint_descent.2 x x
  exact Functor.preimage_map _

end AtomicDescentControls

namespace OverlapControl
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram IndexedMapping
open IndexedDiagram.Control NaturalQuad.Control IndexedCompletionUnit AtomicMapping
open scoped Pseudofunctor.StrongTrans
abbrev x := DoubleDelooping.point G
abbrev F := fourPoint
abbrev R := IndexedCompletionUnit.unit F

def overlap : G :=
  (IndexedMapTriple.chi R.toPairData
    (show ({0,1} : FourOpen) < {0,1,2} by decide)
    (show ({0,1,2} : FourOpen) < {0,1,2,3} by decide) x).hom ⟨0, by decide⟩

theorem overlap_observed : overlap ≠ 1 := by
  unfold overlap
  change (IndexedMapTriple.chi (IndexedCompletionUnit.pairs F) _ _ x).hom _ ≠ _
  rw [chi_component, pointPair_component]
  have e := eq_of_heq (NormalizedAssociator.component_strict F
    (show ({0} : FourOpen) ≤ {0,1} by decide)
    (show ({0,1} : FourOpen) < {0,1,2} by decide)
    (show ({0,1,2} : FourOpen) < {0,1,2,3} by decide)
    (show ({0} : FourOpen) < {0,1} by decide))
  erw [e]
  exact (by decide : (1 : G) * ((1 * (marked * 1))⁻¹) ≠ 1)
theorem ineffective : ¬ GeneralSieveRestriction.AllCoverDescent F := by
  intro h
  let : ((R.obj ∅).mapFunctor x x).IsEquivalence := (unit_object_biequivalence F h ∅).2 x x
  let m : (𝟙 x : x ⟶ x) ⟶ 𝟙 x := marked
  have e : (R.obj ∅).map₂ m = (R.obj ∅).map₂ (𝟙 (𝟙 x)) := by
    funext p
    exact False.elim (Finset.notMem_empty p.val p.property)
  have d := ((R.obj ∅).mapFunctor x x).map_injective (X := 𝟙 x) (Y := 𝟙 x) (a₁ := m) (a₂ := 𝟙 _) e
  exact (by decide : marked ≠ (1 : G)) d

abbrev H := IndexedIdentity.identity (completion F)
abbrev a := arrowId H

def mark : (atomHom H H).obj a ⟶ (atomHom H H).obj a := fun _ =>
  { as := { app := fun _ _ => marked
            naturality := by
              intro y z f
              funext p
              change (1 : G) * 1 * marked = marked * (1 * 1)
              simp } }

def cell : a ⟶ a := liftCell (completion_effective F) mark
theorem distinct : cell ≠ 𝟙 a := by
  intro h
  have e := restrict_cell (completion_effective F) (a := a) (b := a) mark
  rw [show liftCell (completion_effective F) (a := a) (b := a) mark = 𝟙 a from h] at e
  have w := congrArg (fun m => m.as.app (fun _ => x) ⟨0, by decide⟩) (congrFun e 0)
  exact (by decide : (1 : G) ≠ marked) w
end OverlapControl

namespace OverlapControl
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram IndexedMapping
open IndexedDiagram.Control NaturalQuad.Control IndexedCompletionUnit AtomicMapping
open scoped Pseudofunctor.StrongTrans

def action := (Precompose.byUnit F (completion F)).mapFunctor H H
theorem local_equivalence : action.IsEquivalence := unit_local (completion_effective F) H H

theorem survives : action.map cell ≠ 𝟙 (action.obj a) := by
  let := local_equivalence
  intro h
  exact distinct (action.map_injective (h.trans (action.map_id a).symm))

theorem recovered :
    let : action.IsEquivalence := local_equivalence
    action.preimage (action.map cell) = cell := by
  let := local_equivalence
  exact Functor.preimage_map _

def completionLeftRecovery := unitLeftRecovery (completion_effective F)
def completionRightRecovery := unitRightRecovery (completion_effective F)
end OverlapControl

namespace OverlapControl
open CategoryTheory Bicategory SquareKit IndexedDiagram.Control NaturalQuad.Control
open FiniteDiscreteSite SieveMemberPoset

def face (V : FourOpen) (h : V ⊆ first) : Opens coverSieve :=
  ⟨V, Finset.subset_univ _, Or.inl h⟩

abbrev triple := face {0} (by decide)
abbrev double := face {0,1} (by decide)
abbrev member := face first (by decide)

def jointPair : G :=
  (((GeneralSieveRestriction.restriction F coverSieve).obj x).pair
    (show triple < double from show ({0} : FourOpen) < {0,1} by decide)
    (show double < member from show ({0,1} : FourOpen) < first by decide)).hom

theorem jointPair_observed : jointPair ≠ 1 := by
  have e := eq_of_heq (ClosedRestrictionPairComputation.pair_lt F Finset.univ x
    (Finset.subset_univ first) (show ({0} : FourOpen) < {0,1} by decide)
    (show ({0,1} : FourOpen) < first by decide) (by decide))
  have h : jointPair = (1 * (marked * 1) : G) := by
    exact congrArg (fun m => m.hom) e
  rw [h]
  decide
end OverlapControl

namespace OverlapCompositor
open CategoryTheory Bicategory SquareKit Examples.FiniteHigherCompletion.WeakMap
open IndexedDiagram.Control
open scoped Pseudofunctor.StrongTrans

abbrev B (_ : Fin 4) := Source
abbrev C (_ : Fin 4) := Target

def family (L : Pseudofunctor Source Target) :=
  AtomicFamily.family (B := B) (D := C) (fun _ => L)

def loop (U : FourOpen) : (fun _ : U => point) ⟶ (fun _ : U => point) :=
  fun _ => generator

def value (L : Pseudofunctor Source Target) (U : FourOpen) (p : U) : G :=
  (((family L).obj U).mapComp (loop U) (loop U)).hom p

theorem separates (U : FourOpen) (p : U) :
    value weakMap U p ≠ value zeroMap U p := by
  change (Multiplicative.ofAdd 1 * 1 : G) ≠ (Multiplicative.ofAdd 0 * 1 : G)
  decide

theorem chain :
    ∀ U ∈ ([{0}, {0,1}, {0,1,2}, {0,1,2,3}] : List FourOpen),
      ∃ p : U, value weakMap U p ≠ value zeroMap U p := by
  intro U h
  have h0 : (0 : Fin 4) ∈ U := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide
  exact ⟨⟨0, h0⟩, separates _ _⟩

open IndexedProduct PseudofunctorMapping PseudofunctorPostcomposition PseudofunctorComposition

def diagonal (U : FourOpen) := assemble (fun _ : U => Source) (fun _ => Pseudofunctor.id Source)
def atPoint (U : FourOpen) (p : U) :=
  (IndexedProduct.evaluation (fun _ : U => Target) p).toPseudofunctor

theorem atPoint_family (L : Pseudofunctor Source Target) (U : FourOpen) (p : U) :
    (diagonal U).comp (((family L).obj U).comp (atPoint U p)) = L := by
  have e : ((family L).obj U).comp (atPoint U p) =
      (IndexedProduct.evaluation (fun _ : U => Source) p).toPseudofunctor.comp L :=
    assemble_evaluation _ _ p
  rw [e, ← comp_assoc, diagonal, assemble_evaluation, id_comp]

theorem no_overlap_transformation (U : FourOpen) (p : U)
    (a : (family weakMap).obj U ⟶ (family zeroMap).obj U) : False := by
  have b := preTrans (diagonal U) (postTrans (atPoint U p) a)
  rw [atPoint_family, atPoint_family] at b
  exact no_strong_to_zero b
end OverlapCompositor

end SquareKit.FiniteOverlap
