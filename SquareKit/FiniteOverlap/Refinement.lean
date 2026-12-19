import SquareKit.FiniteOverlap.Recovery

/-! Changes of presentation detected by strict inverses on the singleton opens. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.FiniteOverlap.Refinement
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram IndexedMapping
open IndexedMap IndexedMapTriple IndexedMapComposition IndexedSquare
open SquareKit.PseudofunctorMapping SquareKit.PseudofunctorPostcomposition
open FiniteHigherCell SquareCoherence Precompose IndexedProduct
open scoped Pseudofunctor.StrongTrans
open IndexedCompletionUnit StrictPre AtomicMapping PseudofunctorComposition
variable {α : Type} {S T U V : Diagram (Finset α)}
    (P : IndexedMapTriple.Map S T)

structure LocalInverse where
  back : ∀ i : α, Pseudofunctor (T.fiber {i}) (S.fiber {i})
  first : ∀ i, (P.obj {i}).comp (back i) = Pseudofunctor.id _
  second : ∀ i, (back i).comp (P.obj {i}) = Pseudofunctor.id _

def atUnit (S : Diagram (Finset α)) : LocalInverse (IndexedCompletionUnit.unit S) :=
  ⟨project S,section_point S,retract_point S⟩

variable {P} (d : LocalInverse P) {Q : IndexedMapTriple.Map T U}

def chain (e : LocalInverse Q) : LocalInverse (IndexedSquare.compose P Q) where
  back i := (e.back i).comp (d.back i)
  first i := by
    change ((P.obj {i}).comp (Q.obj {i})).comp _ = _
    rw [comp_assoc,← comp_assoc (Q.obj _),e.first,id_comp,d.first]
  second i := by
    change ((e.back i).comp (d.back i)).comp ((P.obj _).comp (Q.obj _)) = _
    rw [comp_assoc,← comp_assoc (d.back _),d.second,id_comp,e.second]

include d in
theorem local_maps (u : Effective U) (H K : IndexedMapTriple.Map T U) :
    ((precompose P).mapFunctor H K).IsEquivalence :=
  local_of_atoms u P d.back d.first d.second H K

open Biequivalence
variable (M : IndexedMapTriple.Map S U)

def family : IndexedMapTriple.Map (completion T) (completion U) :=
  AtomicFamily.family (fun i : α => (d.back i).comp (M.obj {i}))

theorem on_point (i : α) :
    ((IndexedCompletionUnit.unit T).obj {i}).comp ((family d M).obj {i}) =
      ((d.back i).comp (M.obj {i})).comp ((IndexedCompletionUnit.unit U).obj {i}) :=
  family_unit i (fun j : α => (d.back j).comp (M.obj {j}))

variable (u : Effective U)
def extend : IndexedMapTriple.Map T U :=
  IndexedSquare.compose
    (IndexedSquare.compose (IndexedCompletionUnit.unit T) (family d M))
    (DescentLocalInverse.inverseMap U u)

def recovers : Bicategory.Equivalence ((precompose P).obj (extend d M u)) M := by
  apply recover u
  intro i
  change Bicategory.Equivalence ((P.obj {i}).comp
    ((((IndexedCompletionUnit.unit T).obj {i}).comp ((family d M).obj {i})).comp
      (DescentLocalInverse.inverse U u {i}))) _
  rw [on_point,← comp_assoc,← comp_assoc,← comp_assoc,d.first,id_comp,comp_assoc]
  have e := mapEquivalence (pre (M.obj {i})) (DescentLocalInverse.recovery U u {i})
  change Bicategory.Equivalence _ ((M.obj {i}).comp (Pseudofunctor.id _)) at e
  rw [comp_id] at e
  exact e

include d u in
theorem invariant : IsBiequivalence (precompose (T := U) P) :=
  ⟨fun m => ⟨extend d m u,⟨recovers d m u⟩⟩,local_maps d u⟩

def reverseRecovery (N : IndexedMapTriple.Map T U) : Bicategory.Equivalence
    (extend d ((precompose P).obj N) u) N :=
  reflectObjectEquivalence (precompose P) (local_maps d u) (recovers d _ u)

def completed : LocalInverse (liftFamily P) where
  back i := (project T i).comp ((d.back i).comp ((IndexedCompletionUnit.unit S).obj {i}))
  first i := by
    rw [← comp_assoc,lift_project,comp_assoc,← comp_assoc (P.obj _),d.first,id_comp,
      retract_point]
  second i := by
    rw [comp_assoc,comp_assoc,lift_unit,← comp_assoc (d.back _),d.second,id_comp,
      retract_point]

def inverseCompletion : IndexedMapTriple.Map (completion T) (completion S) :=
  AtomicFamily.family d.back

omit d in
theorem cancel_family {F : IndexedMapTriple.Map (completion S) (completion S)}
    (h : ∀ i : α, F.obj {i} = Pseudofunctor.id _) :
    Nonempty (Bicategory.Equivalence F (IndexedIdentity.identity (completion S))) := by
  classical
  refine ⟨recover (completion_effective S) (fun i => ?_)⟩
  rw [h]
  exact Bicategory.Equivalence.id _

open IndexedProductMapping
theorem collapse {B D : α → Type} [∀ p, Bicategory.{0,0} (B p)]
    [∀ p, Bicategory.{0,0} (D p)]
    (L : ∀ p, Pseudofunctor (B p) (D p)) (R : ∀ p, Pseudofunctor (D p) (B p))
    (cancel : ∀ i, (L i).comp (R i) = Pseudofunctor.id _) (W : Finset α) :
    (AtomicFamily.obj L W).comp (AtomicFamily.obj R W) = Pseudofunctor.id _ := by
  unfold AtomicFamily.obj
  rw [comp_assemble]
  have e : (fun p : W => (assemble (fun j : W => D j.val)
        (fun j => (evaluation (fun a : W => B a.val) j).toPseudofunctor.comp (L j.val))).comp
          ((evaluation (fun a : W => D a.val) p).toPseudofunctor.comp (R p.val))) =
      (fun p : W => (evaluation (fun a : W => B a.val) p).toPseudofunctor) := by
    funext p
    rw [← comp_assoc,assemble_evaluation,comp_assoc,cancel,comp_id]
  rw [e]
  rfl

theorem left_open (W : Finset α) :
    ((liftFamily P).obj W).comp ((inverseCompletion d).obj W) = Pseudofunctor.id _ :=
  collapse (fun i => P.obj {i}) d.back d.first W

theorem right_open (W : Finset α) :
    ((inverseCompletion d).obj W).comp ((liftFamily P).obj W) = Pseudofunctor.id _ :=
  collapse d.back (fun i => P.obj {i}) d.second W

def reverse : LocalInverse (inverseCompletion d) :=
  ⟨fun i => (liftFamily P).obj {i},fun _ => right_open d _,fun _ => left_open d _⟩

theorem left : Nonempty (Bicategory.Equivalence
    (IndexedSquare.compose (liftFamily P) (inverseCompletion d))
    (IndexedIdentity.identity (completion S))) := cancel_family (fun _ => left_open d _)

theorem right : Nonempty (Bicategory.Equivalence
    (IndexedSquare.compose (inverseCompletion d) (liftFamily P))
    (IndexedIdentity.identity (completion T))) := cancel_family (fun _ => right_open d _)

/-- Coordinatewise equality includes the action on transformations and modifications. -/
theorem pre_evaluate (P : IndexedMapTriple.Map S T) (i : Finset α) :
    (precompose (T := V) P).comp (IndexedMapping.evaluate i) =
      (IndexedMapping.evaluate (F := T) (T := V) i).comp (pre (P.obj i)) := by
  apply PseudofunctorCoherence.ext
    (F := (precompose (T := V) P).comp (IndexedMapping.evaluate i))
    (G := (IndexedMapping.evaluate (F := T) (T := V) i).comp (pre (P.obj i))) rfl
  · apply heq_of_eq
    funext x
    apply Iso.ext
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · apply heq_of_eq
    funext x y z a b
    apply Iso.ext
    exact (Category.comp_id _).trans (Category.id_comp _).symm

theorem unit_square (P : IndexedMapTriple.Map S T) (i : α) :
    (precompose (T := V) (IndexedSquare.compose (IndexedCompletionUnit.unit S)
      (liftFamily P))).comp (IndexedMapping.evaluate {i}) =
    (precompose (T := V) (IndexedSquare.compose P
      (IndexedCompletionUnit.unit T))).comp (IndexedMapping.evaluate {i}) := by
  rw [pre_evaluate,pre_evaluate]
  exact congrArg (fun R => (IndexedMapping.evaluate (F := completion T) (T := V) {i}).comp
    (pre R)) (lift_unit P i)

def unitComparison (P : IndexedMapTriple.Map S T) :
    Bicategory.Equivalence (IndexedSquare.compose (IndexedCompletionUnit.unit S) (liftFamily P))
      (IndexedSquare.compose P (IndexedCompletionUnit.unit T)) := by
  classical
  refine recover (completion_effective T) (fun i => ?_)
  change Bicategory.Equivalence (((IndexedCompletionUnit.unit S).obj {i}).comp
    ((liftFamily P).obj {i})) _
  rw [lift_unit]
  exact Bicategory.Equivalence.id _

/-- For each pair of maps, compare their entire hom categories after evaluation.
The change of base only reassociates the two endpoint pseudofunctors. -/
theorem successive (P : IndexedMapTriple.Map S T) (Q : IndexedMapTriple.Map T U)
    (H K : IndexedMapTriple.Map U V) (i : Finset α) :
    ((precompose Q).mapFunctor H K ⋙
      (precompose P).mapFunctor ((precompose Q).obj H) ((precompose Q).obj K)) ⋙
      (IndexedMapping.evaluate i).mapFunctor _ _ =
    ((precompose (IndexedSquare.compose P Q)).mapFunctor H K ⋙
      (IndexedMapping.evaluate i).mapFunctor _ _) ⋙
      changeBase (comp_assoc (P.obj i) (Q.obj i) (H.obj i))
        (comp_assoc (P.obj i) (Q.obj i) (K.obj i)) rfl rfl := rfl

def consecutive (P : IndexedMapTriple.Map S T) (Q : IndexedMapTriple.Map T U)
    (H : IndexedMapTriple.Map U V) (v : Effective V) :
    Bicategory.Equivalence ((precompose (IndexedSquare.compose P Q)).obj H)
      ((precompose P).obj ((precompose Q).obj H)) := by
  classical
  refine recover v (fun i => ?_)
  change Bicategory.Equivalence (((P.obj {i}).comp (Q.obj {i})).comp (H.obj {i})) _
  rw [comp_assoc]
  exact Bicategory.Equivalence.id _
end SquareKit.FiniteOverlap.Refinement
