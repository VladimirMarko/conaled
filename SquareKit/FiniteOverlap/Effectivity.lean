import SquareKit.FiniteOverlap.Unit

/-! All-cover descent for completion and the local criterion. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section
namespace SquareKit.FiniteOverlap

namespace RestrictionEvaluation
open CategoryTheory Bicategory SquareKit IndexedDiagram
open ClosedRestriction ClosedRestrictionPseudo IndexedConeBicategory
variable {I J : Type} [PartialOrder I] [PartialOrder J] (F : Diagram I)
  (u : I) (f : J → I) (hf : StrictMono f) (hu : ∀ j, f j ≤ u)

theorem evaluate_restriction (j : J) :
    (restriction F u f hf hu).comp (evaluate j) = vertexPseudo F u (f j) (hu j) := by
  apply PseudofunctorCoherence.ext (F := (restriction F u f hf hu).comp (evaluate j))
    (G := vertexPseudo F u (f j) (hu j)) rfl
  · apply heq_of_eq
    funext x
    apply Iso.ext
    change ((vertexPseudo F u (f j) (hu j)).mapId x).hom ≫ 𝟙 _ = _
    exact Category.comp_id _
  · apply heq_of_eq
    funext x y z a b
    apply Iso.ext
    change ((vertexPseudo F u (f j) (hu j)).mapComp a b).hom ≫ 𝟙 _ = _
    exact Category.comp_id _

variable {α : Type} (B : α → Type) [∀ p, Bicategory.{0,0} (B p)]

theorem atomic_vertex {U V : Finset α} (h : V ≤ U) :
    vertexPseudo (AtomicIndexedDiagram.diagram B) U V h =
      (IndexedProduct.reindex (fun p : U => B p.val)
        (fun p : V => (⟨p.val, h p.property⟩ : U))).toPseudofunctor := by
  by_cases e : V = U
  · subst V
    rw [vertexPseudo_self]
    apply PseudofunctorCoherence.ext (F := Pseudofunctor.id _)
      (G := (IndexedProduct.reindex (fun p : U => B p.val)
        (fun p : U => (⟨p.val, h p.property⟩ : U))).toPseudofunctor) rfl
    · apply heq_of_eq
      rfl
    · apply heq_of_eq
      rfl
  · rw [vertexPseudo_lt _ _ _ h (lt_of_le_of_ne h e)]
    rfl

end RestrictionEvaluation

namespace IndexedProduct
open CategoryTheory Bicategory SquareKit
variable {I J : Type} (B : I → Type) [∀ i, Bicategory.{0,0} (B i)]

theorem reindex_evaluation (f : J → I) (j : J) :
    (reindex B f).toPseudofunctor.comp (evaluation (fun j => B (f j)) j).toPseudofunctor =
      (evaluation B (f j)).toPseudofunctor := by
  apply PseudofunctorCoherence.ext
    (F := (reindex B f).toPseudofunctor.comp (evaluation (fun j => B (f j)) j).toPseudofunctor)
    (G := (evaluation B (f j)).toPseudofunctor) rfl
  · apply heq_of_eq
    funext x
    apply Iso.ext
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
    exact Category.comp_id _
  · apply heq_of_eq
    funext x y z a b
    apply Iso.ext
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
    exact Category.comp_id _

theorem assemble_evaluations :
    assemble B (fun i => (evaluation B i).toPseudofunctor) = Pseudofunctor.id _ := by
  apply PseudofunctorCoherence.ext
    (F := assemble B (fun i => (evaluation B i).toPseudofunctor)) (G := Pseudofunctor.id _) rfl
  · apply heq_of_eq
    funext x
    apply Iso.ext
    rfl
  · apply heq_of_eq
    funext x y z a b
    apply Iso.ext
    rfl

end IndexedProduct

namespace AtomicSieve
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram IndexedCone
open AtomicConeAssembly SieveMemberPoset
variable {α : Type} [DecidableEq α] (B : α → Type) [∀ p, Bicategory.{0,0} (B p)]
  {U : Finset α} (S : Sieve U) (hS : S ∈ FiniteDiscreteSite.topology U)
  (P Q : Cone (diagram B S))

instance familyFull : (familyHom B S hS P Q).Full where
  map_surjective {a b} m := by
    classical
    let n : a ⟶ b := fun p => if hp : p ∈ U then by
        let := pointHom_equivalence B S hS P Q ⟨p, hp⟩
        exact (pointHom B S hS P Q ⟨p, hp⟩).preimage (m ⟨p, hp⟩)
      else
        { obj i := False.elim (hp (i.val.property.choose i.property))
          edge {i j} _ := False.elim (hp (i.val.property.choose i.property)) }
    refine ⟨n, ?_⟩
    funext p
    let := pointHom_equivalence B S hS P Q p
    change (pointHom B S hS P Q p).map (n p.val) = m p
    dsimp only [n]
    simp only [dite_eq_left p.property]
    exact Functor.map_preimage _ _

instance familyEssSurj : (familyHom B S hS P Q).EssSurj where
  mem_essImage t := by
    classical
    let a : ∀ p : α, IndexedConeMapping.Arrow (point B S P p) (point B S Q p) :=
      fun p => if hp : p ∈ U then by
        let := pointHom_equivalence B S hS P Q ⟨p, hp⟩
        exact (pointHom B S hS P Q ⟨p, hp⟩).objPreimage (t ⟨p, hp⟩)
      else
        { obj i := False.elim (hp (i.val.property.choose i.property))
          edge {i j} _ := False.elim (hp (i.val.property.choose i.property))
          coherence {i j k} _ _ := False.elim (hp (i.val.property.choose i.property)) }
    refine ⟨a, ⟨Pi.isoMk (fun p => ?_)⟩⟩
    let := pointHom_equivalence B S hS P Q p
    change (pointHom B S hS P Q p).obj (a p.val) ≅ t p
    dsimp only [a]
    rw [dite_eq_left p.property]
    exact (pointHom B S hS P Q p).objObjPreimageIso (t p)

theorem familyHom_isEquivalence : (familyHom B S hS P Q).IsEquivalence := by
  let := familyFaithful B S hS P Q
  let := familyFull B S hS P Q
  let := familyEssSurj B S hS P Q
  exact {}

theorem evaluation_local_equivalence :
    ((evaluation B S hS).toPrelaxFunctor.mapFunctor P Q).IsEquivalence := by
  let A := AtomicConeHom.toHom B (fun V : Opens S => V.val) (fun _ _ h => h) P Q
  let H := familyHom B S hS P Q
  let : A.IsEquivalence := AtomicConeHom.homEquivalence B _ _ P Q
  let : H.IsEquivalence := familyHom_isEquivalence B S hS P Q
  change (A ⋙ H).IsEquivalence
  infer_instance

end AtomicSieve

namespace AtomicSieve
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram IndexedCone
open AtomicConeAssembly SieveMemberPoset
variable {α : Type} [DecidableEq α] (B : α → Type) [∀ p, Bicategory.{0,0} (B p)]
  {U : Finset α} (S : Sieve U)

def sectionPairs (x : AtomicIndexedDiagram.Fiber B U) (p : α) :
    Pair (ConstantIndexedCone.core (I := PointOpens S p) (B := B p)) where
  obj i := x ⟨p, i.val.property.choose i.property⟩
  edge {i _} _ := 𝟙 (x ⟨p, i.val.property.choose i.property⟩)
  edge_isEquivalenceArrow _ := ⟨Bicategory.Equivalence.id _, rfl⟩
  pair {i _ _} _ _ := Iso.refl (𝟙 (x ⟨p, i.val.property.choose i.property⟩) ≫ 𝟙 _)

def sectionPoint (x : AtomicIndexedDiagram.Fiber B U) (p : α) :
    Cone (ConstantIndexedCone.diagram (I := PointOpens S p) (B := B p)) where
  toPair := sectionPairs B S x p
  coherence h k l := by
    apply Iso.ext
    dsimp only [leftRoute, rightRoute, sectionPairs, ConstantIndexedCone.diagram]
    simp only [ConstantIndexedCone.component_identity]
    dsimp only [ConstantIndexedCone.core]
    simp only [ConstantIndexedCone.comparison_naturality, ConstantIndexedCone.comparison_app]
    dsimp +instances [whiskerLeftIso, whiskerRightIso]
    bicategory

def sectionCone (x : AtomicIndexedDiagram.Fiber B U) : Cone (diagram B S) :=
  assemble B (fun V : Opens S => V.val) (fun _ _ h => h) (sectionPoint B S x)

variable (hS : S ∈ FiniteDiscreteSite.topology U)

theorem evaluation_section (x : AtomicIndexedDiagram.Fiber B U) :
    (evaluation B S hS).obj (sectionCone B S x) = x := rfl

theorem evaluation_biequivalence : IsBiequivalence (evaluation B S hS) := by
  constructor
  · intro x
    exact ⟨sectionCone B S x, ⟨Bicategory.Equivalence.id x⟩⟩
  · exact evaluation_local_equivalence B S hS

end AtomicSieve

namespace AtomicGeneralDescent
open CategoryTheory Bicategory SquareKit IndexedDiagram IndexedConeBicategory
open IndexedProduct IndexedProductMapping RestrictionEvaluation
variable {α : Type} [DecidableEq α] (B : α → Type) [∀ p, Bicategory.{0,0} (B p)]
  {U : Finset α} (S : Sieve U) (hS : S ∈ FiniteDiscreteSite.topology U)

theorem restriction_evaluation :
    (GeneralSieveRestriction.restriction (AtomicIndexedDiagram.diagram B) S).comp
      (AtomicSieve.evaluation B S hS) = Pseudofunctor.id _ := by
  rw [AtomicSieve.evaluation, comp_assemble]
  trans assemble (fun p : U => B p.val) (fun p => (IndexedProduct.evaluation (fun p : U => B p.val) p).toPseudofunctor)
  swap
  · exact assemble_evaluations (fun p : U => B p.val)
  congr 1
  funext p
  rw [← PseudofunctorComposition.comp_assoc]
  change ((ClosedRestrictionPseudo.restriction (AtomicIndexedDiagram.diagram B) U
      Subtype.val (fun _ _ h => h) (fun V => V.property.choose)).comp
      (evaluate (SieveMemberPoset.atom S p.val hS p.property).val)).comp _ = _
  rw [evaluate_restriction, atomic_vertex]
  exact reindex_evaluation (fun p : U => B p.val)
    (fun q : ({p.val} : Finset α) => (⟨q.val, (Finset.singleton_subset_iff.mpr p.property) q.property⟩ : U))
    ⟨p.val, Finset.mem_singleton_self p.val⟩

theorem diagram_allCoverDescent : GeneralSieveRestriction.AllCoverDescent (AtomicIndexedDiagram.diagram B) := by
  intro U S hS
  exact Biequivalence.of_comp_right
    (GeneralSieveRestriction.restriction (AtomicIndexedDiagram.diagram B) S)
    (AtomicSieve.evaluation B S hS)
    (by rw [restriction_evaluation B S hS]; exact Biequivalence.id)
    (AtomicSieve.evaluation_biequivalence B S hS)

end AtomicGeneralDescent

namespace IndexedCompletionUnit
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram
variable {α : Type} [DecidableEq α] (F : Diagram (Finset α))

theorem completion_descent : GeneralSieveRestriction.AllCoverDescent (completion F) :=
  AtomicGeneralDescent.diagram_allCoverDescent (fun p => F.fiber {p})

theorem unit_object_biequivalence (hF : GeneralSieveRestriction.AllCoverDescent F) (U : Finset α) :
    IsBiequivalence ((unit F).obj U) :=
  GeneralSieveRestriction.atomic_criterion F hF U

/-- The local condition used for lifting. It follows from all-cover descent
and can also be checked directly in the two-point presentation. -/
def Effective : Prop := ∀ U : Finset α, IsBiequivalence ((unit F).obj U)

theorem effective (hF : GeneralSieveRestriction.AllCoverDescent F) : Effective F :=
  unit_object_biequivalence F hF

theorem completion_effective : Effective (completion F) :=
  effective _ (completion_descent F)

end IndexedCompletionUnit

end SquareKit.FiniteOverlap
