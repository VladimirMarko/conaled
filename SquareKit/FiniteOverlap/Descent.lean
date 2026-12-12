import SquareKit.FiniteOverlap.RestrictionFunctor
import SquareKit.FiniteOverlap.SieveCones

/-! Covering-sieve descent and its consequence for the atomic cover. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section
namespace SquareKit.FiniteOverlap

namespace GeneralSieveRestriction
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram IndexedCone SieveMemberPoset
variable {α : Type} [DecidableEq α] (F : Diagram (Finset α)) {U : Finset α} (S : Sieve U)

def diagram : Diagram (Opens S) := IndexedConeReindex.diagram Subtype.val (fun _ _ h => h) F

def restriction : Pseudofunctor (F.fiber U) (Cone (diagram F S)) :=
  ClosedRestrictionPseudo.restriction F U Subtype.val (fun _ _ h => h) (fun V => V.property.choose)

/-- Restriction to every covering sieve is essentially surjective up to
equivalence and induces equivalences of all hom categories. -/
def AllCoverDescent : Prop := ∀ (U : Finset α) (S : Sieve U), S ∈ FiniteDiscreteSite.topology U →
  IsBiequivalence (restriction F S)

end GeneralSieveRestriction

namespace EmptyCone
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram IndexedCone
open IndexedConeMapping IndexedConeBicategory ContractibleBicategory
variable {I : Type} [PartialOrder I] [IsEmpty I] (F : Diagram I)

def point : Cone F where
  obj i := isEmptyElim i
  edge {i} _ := isEmptyElim i
  edge_isEquivalenceArrow {i} _ := isEmptyElim i
  pair {i} _ _ := isEmptyElim i
  coherence {i} _ _ _ := isEmptyElim i

instance arrowsNonempty (P Q : Cone F) : Nonempty (P ⟶ Q) := ⟨{
  obj i := isEmptyElim i
  edge {i} _ := isEmptyElim i
  coherence {i} _ _ := isEmptyElim i }⟩

instance cellsUnique (P Q : Cone F) (a b : P ⟶ Q) : Unique (a ⟶ b) where
  default := {
    obj i := isEmptyElim i
    edge {i} _ := isEmptyElim i }
  uniq _ := Cell.ext _ _ (fun i => isEmptyElim i)

theorem terminal_biequivalence : IsBiequivalence (toTerminal (C := Cone F)) := by
  constructor
  · intro z
    refine ⟨point F, ?_⟩
    have h : (toTerminal (C := Cone F)).obj (point F) = z := Subsingleton.elim _ _
    rw [h]
    exact ⟨Bicategory.Equivalence.id z⟩
  · intro P Q
    exact {
      faithful := { map_injective := by intro a b m n h; exact Subsingleton.elim _ _ }
      full := { map_surjective := by intro a b m; exact ⟨default, Subsingleton.elim _ _⟩ }
      essSurj := { mem_essImage := fun a => ⟨Classical.choice (arrowsNonempty F P Q),
        ⟨uniqueIso _ _⟩⟩ } }

end EmptyCone

namespace GeneralSieveRestriction
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram IndexedCone SieveMemberPoset
open ContractibleBicategory
variable {α : Type} [DecidableEq α] (F : Diagram (Finset α))

instance botOpensIsEmpty (U : Finset α) : IsEmpty (Opens (⊥ : Sieve U)) :=
  ⟨fun V => V.property.choose_spec⟩

def emptyToTerminal : Pseudofunctor (F.fiber ∅) Terminal :=
  (restriction F (⊥ : Sieve ∅)).comp toTerminal

theorem empty_terminal (hF : AllCoverDescent F) : IsBiequivalence (emptyToTerminal F) :=
  Biequivalence.comp _ _ (hF ∅ ⊥ (FiniteDiscreteSite.empty_cover _))
    (EmptyCone.terminal_biequivalence _)

end GeneralSieveRestriction

namespace AtomicCover
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram IndexedCone SieveMemberPoset
variable {α : Type} [DecidableEq α] (U : Finset α)

def sieve : Sieve U where
  arrows {V} _ := V.card ≤ 1
  downward_closed h g := (Finset.card_le_card (leOfHom g)).trans h

theorem covers : sieve U ∈ FiniteDiscreteSite.topology U := by
  rw [FiniteDiscreteSite.cover_iff_singletons]
  intro p hp
  exact le_rfl

def atom (p : U) : Opens (sieve U) :=
  ⟨{p.val}, Finset.singleton_subset_iff.mpr p.property, le_rfl⟩

def empty : Opens (sieve U) := ⟨∅, Finset.empty_subset U, by simp [sieve]⟩

theorem cases_open (V : Opens (sieve U)) : V = empty U ∨ ∃ p : U, V = atom U p := by
  by_cases h : V.val = ∅
  · exact Or.inl (Subtype.ext h)
  · have hc : V.val.card = 1 := Nat.le_antisymm V.property.choose_spec
      (Nat.succ_le_of_lt (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)))
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc
    have hm : p ∈ V.val := hp ▸ Finset.mem_singleton_self p
    exact Or.inr ⟨⟨p, V.property.choose hm⟩, Subtype.ext hp⟩

omit [DecidableEq α] in
theorem lower_empty {V W : Opens (sieve U)} (h : V < W) : V = empty U := by
  have hc : V.val.card < W.val.card := Finset.card_lt_card h
  have hw : W.val.card ≤ 1 := W.property.choose_spec
  have hv : V.val.card = 0 := by omega
  exact Subtype.ext (Finset.card_eq_zero.mp hv)

omit [DecidableEq α] in
theorem no_triangle {V W X : Opens (sieve U)} (h : V < W) (k : W < X) : False := by
  have hv := lower_empty U h
  have hw := lower_empty U k
  rw [hv, hw] at h
  exact lt_irrefl _ h

variable (F : Diagram (Finset α))
def projection : Pseudofunctor (Cone (GeneralSieveRestriction.diagram F (sieve U)))
    (∀ p : U, F.fiber {p.val}) :=
  IndexedProduct.assemble (fun p : U => F.fiber {p.val})
    (fun p => IndexedConeBicategory.evaluate (atom U p))

def atomicRestriction : Pseudofunctor (F.fiber U) (∀ p : U, F.fiber {p.val}) :=
  IndexedProduct.assemble (fun p : U => F.fiber {p.val})
    (fun p => ClosedRestriction.vertexPseudo F U {p.val} (Finset.singleton_subset_iff.mpr p.property))

end AtomicCover

namespace AtomicCover
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram IndexedCone SieveMemberPoset
variable {α : Type} [DecidableEq α] (U : Finset α) (F : Diagram (Finset α))

omit [DecidableEq α] in
theorem restriction_projection :
    (GeneralSieveRestriction.restriction F (sieve U)).comp (projection U F) = atomicRestriction U F := by
  apply PseudofunctorCoherence.ext
    (F := (GeneralSieveRestriction.restriction F (sieve U)).comp (projection U F))
    (G := atomicRestriction U F) rfl
  · apply heq_of_eq
    funext x
    apply Iso.ext
    funext p
    change ((ClosedRestriction.vertexPseudo F U {p.val} _).mapId x).hom ≫ 𝟙 _ = _
    exact Category.comp_id _
  · apply heq_of_eq
    funext x y z a b
    apply Iso.ext
    funext p
    change ((ClosedRestriction.vertexPseudo F U {p.val} _).mapComp a b).hom ≫ 𝟙 _ = _
    exact Category.comp_id _

end AtomicCover

namespace AtomicCover
open CategoryTheory Bicategory SquareKit IndexedDiagram IndexedCone SieveMemberPoset
universe v
variable {α : Type} [DecidableEq α] (U : Finset α)

omit [DecidableEq α] in
theorem atom_injective : Function.Injective (atom U) := by
  intro p q h
  apply Subtype.ext
  exact Finset.singleton_injective (congrArg Subtype.val h)

omit [DecidableEq α] in
theorem atom_ne_empty (p : U) : atom U p ≠ empty U := by
  intro h
  have h' := congrArg Subtype.val h
  exact Finset.singleton_ne_empty p.val h'

def selectedAtom (V : Opens (sieve U)) (h : V ≠ empty U) : U :=
  Classical.choose ((cases_open U V).resolve_left h)

theorem selectedAtom_spec (V : Opens (sieve U)) (h : V ≠ empty U) : V = atom U (selectedAtom U V h) :=
  Classical.choose_spec ((cases_open U V).resolve_left h)

theorem selectedAtom_atom (p : U) (h : atom U p ≠ empty U) : selectedAtom U (atom U p) h = p :=
  atom_injective U (selectedAtom_spec U (atom U p) h).symm

def extend {D : Opens (sieve U) → Sort v} (e : D (empty U)) (a : ∀ p, D (atom U p))
    (V : Opens (sieve U)) : D V := by
  classical
  exact if h : V = empty U then h.symm ▸ e else (selectedAtom_spec U V h).symm ▸ a (selectedAtom U V h)

theorem extend_empty {D : Opens (sieve U) → Sort v} (e : D (empty U)) (a : ∀ p, D (atom U p)) :
    extend U e a (empty U) = e := by simp [extend]

omit [DecidableEq α] in
theorem transport_atom {D : Opens (sieve U) → Sort v} (a : ∀ p, D (atom U p))
    {p q : U} (h : atom U p = atom U q) : h ▸ a p = a q := by
  have hpq := atom_injective U h
  subst q
  rfl

theorem extend_atom {D : Opens (sieve U) → Sort v} (e : D (empty U)) (a : ∀ p, D (atom U p)) (p : U) :
    extend U e a (atom U p) = a p := by
  classical
  dsimp only [extend]
  rw [dite_eq_right (atom_ne_empty U p)]
  exact transport_atom U a (selectedAtom_spec U (atom U p) (atom_ne_empty U p)).symm

end AtomicCover

namespace AtomicCoverHom
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram IndexedCone SieveMemberPoset
open AtomicCover IndexedConeMapping IndexedConeBicategory ContractibleBicategory
variable {α : Type} [DecidableEq α] (U : Finset α) (F : Diagram (Finset α))
  [∀ (x y : F.fiber ∅) (a b : x ⟶ y), Unique (a ⟶ b)]
  {P Q : Cone (GeneralSieveRestriction.diagram F (sieve U))}

def liftCell {a b : P ⟶ Q}
    (m : (projection U F).map a ⟶ (projection U F).map b) : Cell a b where
  obj := extend U default m
  edge {V W} h := by
    obtain rfl := lower_empty U h
    exact Subsingleton.elim _ _

theorem liftCell_atom {a b : P ⟶ Q}
    (m : (projection U F).map a ⟶ (projection U F).map b) (p : U) :
    (liftCell U F m).obj (atom U p) = m p := by
  dsimp only [liftCell]
  exact extend_atom U (D := fun V => a.obj V ⟶ b.obj V) _ m p

instance projectionFaithful (P Q : Cone (GeneralSieveRestriction.diagram F (sieve U))) :
    ((projection U F).toPrelaxFunctor.mapFunctor P Q).Faithful where
  map_injective := by
    intro a b m n hm
    apply Cell.ext
    intro V
    rcases cases_open U V with rfl | ⟨p, rfl⟩
    · exact Subsingleton.elim _ _
    · exact congrArg (fun t => t p) hm

instance projectionFull (P Q : Cone (GeneralSieveRestriction.diagram F (sieve U))) :
    ((projection U F).toPrelaxFunctor.mapFunctor P Q).Full where
  map_surjective := by
    intro a b m
    exact ⟨liftCell U F m, funext (liftCell_atom U F m)⟩

variable [∀ x y : F.fiber ∅, Nonempty (x ⟶ y)]
def liftArrow (a : (projection U F).obj P ⟶ (projection U F).obj Q) : P ⟶ Q where
  obj := extend U (Classical.choice (inferInstance : Nonempty (P.obj (empty U) ⟶ Q.obj (empty U)))) a
  edge {V W} h := by
    obtain rfl := lower_empty U h
    exact uniqueIso _ _
  coherence h k := False.elim (no_triangle U h k)

theorem liftArrow_atom (a : (projection U F).obj P ⟶ (projection U F).obj Q) (p : U) :
    (liftArrow U F a).obj (atom U p) = a p := by
  dsimp only [liftArrow]
  exact extend_atom U (D := fun V => P.obj V ⟶ Q.obj V) _ a p

instance projectionEssSurj (P Q : Cone (GeneralSieveRestriction.diagram F (sieve U))) :
    ((projection U F).toPrelaxFunctor.mapFunctor P Q).EssSurj where
  mem_essImage a := ⟨liftArrow U F a, ⟨eqToIso (funext (liftArrow_atom U F a))⟩⟩

theorem projection_local (P Q : Cone (GeneralSieveRestriction.diagram F (sieve U))) :
    ((projection U F).toPrelaxFunctor.mapFunctor P Q).IsEquivalence := {}

end AtomicCoverHom

namespace AtomicCoverProjection
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram IndexedCone SieveMemberPoset
open AtomicCover AtomicCoverHom ContractibleBicategory
variable {α : Type} [DecidableEq α] (U : Finset α) (F : Diagram (Finset α))
  [∀ (x y : F.fiber ∅) (a b : x ⟶ y), Unique (a ⟶ b)]
  [∀ x y : F.fiber ∅, Nonempty (x ⟶ y)]
  (e : F.fiber ∅) (x : ∀ p : U, F.fiber {p.val})

def vertex : ∀ V : Opens (sieve U), F.fiber V.val := extend U e x

def edgeEquivalence {V W : Opens (sieve U)} (h : V < W) : Bicategory.Equivalence
    ((F.restriction h).obj (vertex U F e x W)) (vertex U F e x V) := by
  obtain rfl := lower_empty U h
  exact BicategoryIsoComma.uniqueEquivalence _ _

def sectionCone : Cone (GeneralSieveRestriction.diagram F (sieve U)) where
  obj := vertex U F e x
  edge h := (edgeEquivalence U F e x h).hom
  edge_isEquivalenceArrow h := ⟨edgeEquivalence U F e x h, rfl⟩
  pair h k := False.elim (no_triangle U h k)
  coherence h k _ := False.elim (no_triangle U h k)

theorem projection_section : (projection U F).obj (sectionCone U F e x) = x := by
  funext p
  exact extend_atom U (D := fun V : Opens (sieve U) => F.fiber V.val) e x p

include e in
theorem projection_biequivalence : IsBiequivalence (projection U F) := by
  constructor
  · intro x
    exact ⟨sectionCone U F e x, ⟨FiniteHigherCompletion.equalityEquivalence (projection_section U F e x)⟩⟩
  · exact projection_local U F

end AtomicCoverProjection

namespace GeneralSieveRestriction
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram ContractibleBicategory
variable {α : Type} [DecidableEq α] (F : Diagram (Finset α))

theorem atomic_criterion (hF : AllCoverDescent F) (U : Finset α) :
    IsBiequivalence (AtomicCover.atomicRestriction U F) := by
  have he := empty_terminal F hF
  let := arrows_of_terminal_hom_equivalence (emptyToTerminal F) he.2
  let := cellsOfTerminalHomEquivalence (emptyToTerminal F) he.2
  obtain ⟨e, _⟩ := he.1 (DoubleDelooping.point PUnit)
  have h := Biequivalence.comp (restriction F (AtomicCover.sieve U)) (AtomicCover.projection U F)
    (hF U _ (AtomicCover.covers U)) (AtomicCoverProjection.projection_biequivalence U F e)
  rwa [AtomicCover.restriction_projection U F] at h

end GeneralSieveRestriction

end SquareKit.FiniteOverlap
