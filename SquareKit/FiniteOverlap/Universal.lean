import SquareKit.FiniteOverlap.LiftCells

/-! Biequivalence of mapping bicategories induced by unit precomposition. -/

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
  {H K J : IndexedMapTriple.Map S T}
  {i j k : Finset α} (h : i < j) (q : j < k)
open IndexedCompletionUnit SquareKit.PseudofunctorComposition IndexedProductMapping
def project (S : Diagram (Finset α)) (p : α) : Pseudofunctor ((completion S).fiber {p}) (S.fiber {p}) :=
  (evaluation (fun a : ({p} : Finset α) => S.fiber {a.val}) ⟨p, by simp⟩).toPseudofunctor

theorem section_point (S : Diagram (Finset α)) (p : α) :
    ((IndexedCompletionUnit.unit S).obj {p}).comp (project S p) = Pseudofunctor.id _ :=
  (assemble_evaluation _ _ (⟨p, by simp⟩ : ({p} : Finset α))).trans
    (ClosedRestriction.vertexPseudo_self S {p})

theorem retract_point (S : Diagram (Finset α)) (p : α) :
    (project S p).comp ((IndexedCompletionUnit.unit S).obj {p}) = Pseudofunctor.id _ := by
  let U := ({p} : Finset α)
  let B := fun a : U => S.fiber {a.val}
  change (project S p).comp (AtomicCover.atomicRestriction U S) = _
  unfold AtomicCover.atomicRestriction
  rw [comp_assemble]
  have e : (fun a : U => (project S p).comp (ClosedRestriction.vertexPseudo S U {a.val}
      (Finset.singleton_subset_iff.mpr a.property))) =
      fun a : U => (evaluation B a).toPseudofunctor := by
    funext a
    obtain ⟨x, hx⟩ := a
    obtain rfl := Finset.mem_singleton.mp hx
    dsimp only [U]
    rw [ClosedRestriction.vertexPseudo_self, comp_id]
    rfl
  rw [e]
  rfl

def atoms (S T : Diagram (Finset α)) : Pseudofunctor (IndexedMapTriple.Map S T)
    (∀ p : α, Pseudofunctor (S.fiber {p}) (T.fiber {p})) :=
  assemble _ (fun p => IndexedMapping.evaluate {p})

def recover (hT : IndexedCompletionUnit.Effective T)
    (e : ∀ p : α, Bicategory.Equivalence (H.obj {p}) (K.obj {p})) : Bicategory.Equivalence H K :=
  Biequivalence.reflectObjectEquivalence (atoms S T) (fun a b => atom_local hT a b)
    (AtomicConeAssembly.productEquivalence e)
end AtomicMapping

namespace StrictPre
open CategoryTheory Bicategory SquareKit HigherCategory PseudofunctorMapping PseudofunctorComposition
open scoped Pseudofunctor.StrongTrans
variable {A B C : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B] [Bicategory.{0,0} C]
def changeBase {F G F' G' : Pseudofunctor A B}
    (eF : F = F') (eG : G = G')
    (pF : F.toPrelaxFunctor = F'.toPrelaxFunctor)
    (pG : G.toPrelaxFunctor = G'.toPrelaxFunctor) : (F ⟶ G) ⥤ (F' ⟶ G') := by
  cases F; cases G; cases F'; cases G'; cases pF; cases pG
  exact { obj := fun a => ConstantIndexedCone.rebase a eF eG rfl rfl
          map := fun m => { as := { app := m.as.app, naturality := m.as.naturality } }
          map_id := fun _ => rfl
          map_comp := fun _ _ => rfl }

instance {F G F' G' : Pseudofunctor A B}
    (eF : F = F') (eG : G = G')
    (pF : F.toPrelaxFunctor = F'.toPrelaxFunctor)
    (pG : G.toPrelaxFunctor = G'.toPrelaxFunctor) :
    (changeBase eF eG pF pG).IsEquivalence := by
  subst F' G'
  exact inferInstanceAs (𝟭 (F ⟶ G)).IsEquivalence

abbrev action (R : Pseudofunctor A B) (F G : Pseudofunctor B C) :=
  (pre R).toPrelaxFunctor.mapFunctor F G

theorem twice (R : Pseudofunctor A B) (Q : Pseudofunctor B A)
    (e : Q.comp R = Pseudofunctor.id B) (F G : Pseudofunctor B C) :
    (action R F G ⋙ action Q (R.comp F) (R.comp G)).IsEquivalence := by
  have h : (action (Q.comp R) F G).IsEquivalence := by
    rw [e]
    exact inferInstanceAs (changeBase (id_comp F).symm (id_comp G).symm rfl rfl).IsEquivalence
  exact inferInstanceAs (action (Q.comp R) F G ⋙
    changeBase (comp_assoc Q R F) (comp_assoc Q R G) rfl rfl).IsEquivalence

theorem local_action (R : Pseudofunctor A B) (Q : Pseudofunctor B A)
    (e : Q.comp R = Pseudofunctor.id B) (d : R.comp Q = Pseudofunctor.id A)
    (F G : Pseudofunctor B C) : (action R F G).IsEquivalence := by
  let L := action R F G
  let M := action Q (R.comp F) (R.comp G)
  let N := action R (Q.comp (R.comp F)) (Q.comp (R.comp G))
  let : (L ⋙ M).IsEquivalence := twice R Q e F G
  let : (M ⋙ N).IsEquivalence := twice Q R d _ _
  let : N.Faithful := by
    unfold N
    let := twice R Q e (Q.comp (R.comp F)) (Q.comp (R.comp G))
    exact Functor.Faithful.of_comp (action R (Q.comp (R.comp F)) (Q.comp (R.comp G))) (action Q (R.comp (Q.comp (R.comp F))) (R.comp (Q.comp (R.comp G))))
  let : M.IsEquivalence :=
    { faithful := Functor.Faithful.of_comp M N
      full := Functor.Full.of_comp_faithful M N
      essSurj := { mem_essImage := fun y =>
        ⟨L.obj ((L ⋙ M).objPreimage y), ⟨(L ⋙ M).objObjPreimageIso y⟩⟩ } }
  exact Functor.isEquivalence_of_comp_right L M
end StrictPre

namespace AtomicMapping
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram IndexedMapping
open IndexedMap IndexedMapTriple IndexedMapComposition IndexedSquare
open SquareKit.PseudofunctorMapping SquareKit.PseudofunctorPostcomposition
open FiniteHigherCell SquareCoherence Precompose IndexedProduct
open scoped Pseudofunctor.StrongTrans
variable {α : Type} [DecidableEq α] {S T : Diagram (Finset α)}
  (hT : IndexedCompletionUnit.Effective T)
  {H K J : IndexedMapTriple.Map S T}
  {i j k : Finset α} (h : i < j) (q : j < k)
open IndexedCompletionUnit StrictPre

omit [DecidableEq α] in
include hT in
theorem local_of_atoms {D : Diagram (Finset α)} (R : IndexedMapTriple.Map S D)
    (back : ∀ i : α, Pseudofunctor (D.fiber {i}) (S.fiber {i}))
    (first : ∀ i, (R.obj {i}).comp (back i) = Pseudofunctor.id _)
    (second : ∀ i, (back i).comp (R.obj {i}) = Pseudofunctor.id _)
    (H K : IndexedMapTriple.Map D T) :
    ((precompose R).mapFunctor H K).IsEquivalence := by
  let A := (precompose R).mapFunctor H K
  let B := atomHom ((precompose R).obj H) ((precompose R).obj K)
  let P := fun p : α => action (R.obj {p}) (H.obj {p}) (K.obj {p})
  let : B.IsEquivalence := atom_local hT _ _
  let : ∀ p, (P p).IsEquivalence := fun p => local_action _ (back p) (second p) (first p) _ _
  let := atom_local hT H K
  let : (A ⋙ B).IsEquivalence := inferInstanceAs (atomHom H K ⋙ Functor.pi P).IsEquivalence
  exact Functor.isEquivalence_of_comp_right A B

include hT in
theorem unit_local (H K : IndexedMapTriple.Map (completion S) T) :
    ((byUnit S T).mapFunctor H K).IsEquivalence :=
  local_of_atoms hT (IndexedCompletionUnit.unit S) (project S) (section_point S) (retract_point S) H K
end AtomicMapping

namespace AtomicMapping
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram IndexedMapping
open IndexedMap IndexedMapTriple IndexedMapComposition IndexedSquare
open SquareKit.PseudofunctorMapping SquareKit.PseudofunctorPostcomposition
open FiniteHigherCell SquareCoherence Precompose IndexedProduct
open scoped Pseudofunctor.StrongTrans
variable {α : Type} [DecidableEq α] {S T : Diagram (Finset α)}
  (hT : IndexedCompletionUnit.Effective T)
  {H K J : IndexedMapTriple.Map S T}
  {i j k : Finset α} (h : i < j) (q : j < k)
open IndexedCompletionUnit StrictPre
open PseudofunctorComposition Biequivalence DescentLocalInverse
variable (H : IndexedMapTriple.Map S T) (p : α)
def liftFamily : IndexedMapTriple.Map (completion S) (completion T) :=
  AtomicFamily.family (fun p : α => H.obj {p})

omit [DecidableEq α] in
theorem lift_project :
    ((liftFamily H).obj {p}).comp (project T p) = (project S p).comp (H.obj {p}) :=
  assemble_evaluation _ _ (⟨p, by simp⟩ : ({p} : Finset α))

omit [DecidableEq α] in
theorem family_unit (L : ∀ i : α, Pseudofunctor (S.fiber {i}) (T.fiber {i})) :
    ((IndexedCompletionUnit.unit S).obj {p}).comp ((AtomicFamily.family L).obj {p}) =
      (L p).comp ((IndexedCompletionUnit.unit T).obj {p}) := by
  have a : ((AtomicFamily.family L).obj {p}).comp (project T p) =
      (project S p).comp (L p) := assemble_evaluation _ _ (⟨p,by simp⟩ : ({p} : Finset α))
  have w := congrArg (fun R => ((IndexedCompletionUnit.unit S).obj {p}).comp
    (R.comp ((IndexedCompletionUnit.unit T).obj {p}))) a
  rw [comp_assoc _ (project T p), retract_point, comp_id, comp_assoc (project S p),
    ← comp_assoc _ (project S p), section_point, id_comp] at w
  exact w

omit [DecidableEq α] in
theorem lift_unit :
    ((IndexedCompletionUnit.unit S).obj {p}).comp ((liftFamily H).obj {p}) =
      (H.obj {p}).comp ((IndexedCompletionUnit.unit T).obj {p}) :=
  family_unit p (fun i : α => H.obj {i})

/-- Extend the family of singleton maps to products, then use the inverse
constructed from local effectivity of the target. -/
def extension : IndexedMapTriple.Map (completion S) T :=
  IndexedSquare.compose (liftFamily H) (inverseMap T hT)

def pointRecovery : Bicategory.Equivalence (((byUnit S T).obj (extension hT H)).obj {p}) (H.obj {p}) := by
  change Bicategory.Equivalence
    (((IndexedCompletionUnit.unit S).obj {p}).comp
      (((liftFamily H).obj {p}).comp (DescentLocalInverse.inverse T hT {p}))) _
  rw [← comp_assoc, lift_unit, comp_assoc]
  have e := mapEquivalence (pre (H.obj {p})) (DescentLocalInverse.recovery T hT {p})
  change Bicategory.Equivalence _ ((H.obj {p}).comp (Pseudofunctor.id _)) at e
  rw [comp_id] at e
  exact e

def extensionRecovery : Bicategory.Equivalence ((byUnit S T).obj (extension hT H)) H :=
  recover hT (pointRecovery hT H)

include hT in
theorem effective_universal : IsBiequivalence (byUnit S T) := by
  refine ⟨?_, unit_local hT⟩
  intro M
  exact ⟨extension hT M, ⟨extensionRecovery hT M⟩⟩

def restrictionRecovery (K : IndexedMapTriple.Map (completion S) T) :
    Bicategory.Equivalence (extension hT ((byUnit S T).obj K)) K :=
  reflectObjectEquivalence (byUnit S T) (unit_local hT) (extensionRecovery hT _)
/-- Precomposition by the completion unit is a biequivalence for every
target satisfying descent on all covering sieves. -/
theorem universal (d : GeneralSieveRestriction.AllCoverDescent T) :
    IsBiequivalence (byUnit S T) := effective_universal (effective T d)
end AtomicMapping

end SquareKit.FiniteOverlap
