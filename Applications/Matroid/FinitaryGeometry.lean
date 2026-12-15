import Applications.Matroid.FlatLifts
import Mathlib.Order.CompactlyGenerated.Basic

/-! # Compact atoms and finitary geometry

Finite character of atom closure is exactly compactness of the atoms. On flat
lattices this detects finitarity even in the presence of parallel copies and loops.
-/
set_option autoImplicit false
set_option warningAsError true

open Set
namespace Applications.Matroid
namespace Geometric
variable {L : Type*} [CompleteLattice L]

/-- An atom below a join of atoms already lies below a finite subjoin. -/
theorem finite_subjoin {p : Atom L} (hp : IsCompactElement p.val)
    {X : Set (Atom L)} (h : p.val ≤ joinAtoms L X) :
    ∃ Y ⊆ X, Y.Finite ∧ p.val ≤ joinAtoms L Y := by
  obtain ⟨t, ht, he⟩ := (isCompactElement_iff_exists_le_sSup_of_le_sSup _).mp hp _ h
  refine ⟨Subtype.val ⁻¹' (↑t : Set L), ?_, t.finite_toSet.preimage Subtype.val_injective.injOn, ?_⟩
  · intro a ha
    obtain ⟨b, hb, hba⟩ := ht ha
    exact (Subtype.ext hba : b = a) ▸ hb
  · apply he.trans
    apply Finset.sup_le
    intro a ha
    obtain ⟨b, _, rfl⟩ := ht ha
    exact le_sSup ⟨b, ha, rfl⟩

variable (L) [IsAtomistic L] [IsUpperModularLattice L]

theorem finiteCharacter_iff :
    (exchangeClosure L).FiniteCharacter ↔ ∀ p : Atom L, IsCompactElement p.val := by
  refine ⟨?_, fun hcompact _ p h ↦ finite_subjoin (p := p) (hcompact p) h⟩
  intro hc p
  apply (isCompactElement_iff_exists_le_iSup_of_le_iSup _).mpr
  intro ι f hp
  have hj : iSup f ≤ joinAtoms L (⋃ i, below L (f i)) := by
    apply iSup_le
    intro i
    exact (join_below L (f i)).symm.le.trans (by
      exact sSup_le_sSup (image_mono (subset_iUnion (fun j ↦ below L (f j)) i)))
  obtain ⟨Y, hY, hf, hy⟩ := hc (X := ⋃ i, below L (f i)) (x := p) (hp.trans hj)
  obtain ⟨I, hI, hi⟩ := finite_subset_iUnion hf hY
  refine ⟨hI.toFinset, (show p.val ≤ joinAtoms L Y from hy).trans ((join_le_iff L _ _).mpr ?_)⟩
  intro q hq
  obtain ⟨i, hi', hqi⟩ := mem_iUnion₂.mp (hi hq)
  exact (show q.val ≤ f i from hqi).trans (Finset.le_sup (f := f) (hI.mem_toFinset.mpr hi'))

end Geometric

namespace Flat
variable {α : Type*} (M : _root_.Matroid α)

/-- In a finitary matroid even the span of a loop or an outside label is compact. -/
theorem compact_span_singleton [M.Finitary] (x : α) : IsCompactElement (span M {x}) := by
  apply (isCompactElement_iff_exists_le_iSup_of_le_iSup _).mpr
  intro ι f h
  by_cases hx : x ∈ M.E
  · have hj : iSup f ≤ span M (⋃ i, carrier M (f i)) := by
      apply iSup_le
      intro i y hy
      exact M.mem_closure_of_mem' (mem_iUnion.mpr ⟨i, hy⟩) (carrier_subset M _ hy)
    obtain ⟨Y, hY, hf, _, hy⟩ := _root_.Matroid.exists_mem_finite_closure_of_mem_closure
      ((span_singleton_le_iff M hx _).mp (h.trans hj) :
        x ∈ M.closure (⋃ i, carrier M (f i)))
    obtain ⟨I, hI, hi⟩ := finite_subset_iUnion hf hY
    refine ⟨hI.toFinset, ((span_singleton_le_iff M hx (span M Y)).mpr hy).trans
      ((span_le_iff M _ _).mpr ?_)⟩
    intro y hmem
    obtain ⟨i, hi', hfy⟩ := mem_iUnion₂.mp (hi hmem.1)
    exact (show f i ≤ hI.toFinset.sup f from Finset.le_sup (hI.mem_toFinset.mpr hi')) hfy
  · exact ⟨∅, (span_le_iff M _ _).mpr (by simp [hx])⟩

/-- The flat order detects finitarity without simplicity or a bound on rank. -/
theorem finitary_iff_compact_atoms :
    M.Finitary ↔ ∀ p : Geometric.Atom (Flat M), IsCompactElement p.val := by
  constructor
  · intro h p
    obtain ⟨e, rfl⟩ := parallelClass_surjective M p
    exact compact_span_singleton M e.val
  intro hc
  apply (ExchangeClosure.ofMatroid_finiteCharacter_iff M).mp
  intro X x hx
  change x ∈ M.closure X at hx
  by_cases hl : x ∈ M.closure ∅
  · exact ⟨∅, empty_subset _, finite_empty, hl⟩
  let e : {x // M.IsNonloop x} := ⟨x, hl, M.closure_subset_ground X hx⟩
  let f : X → Flat M := fun y ↦ span M {y.val}
  have hj : span M X ≤ iSup f := by
    apply (span_le_iff M _ _).mpr
    intro y hy
    exact (span_singleton_le_iff M hy.2 _).mp (le_iSup f (⟨y, hy.1⟩ : X))
  obtain ⟨t, ht⟩ := (isCompactElement_iff_exists_le_iSup_of_le_iSup _).mp
    (hc (parallelClass M e)) X f (((parallelClass_le_iff M e (span M X)).mpr hx).trans hj)
  refine ⟨Subtype.val '' (↑t : Set X), by rintro _ ⟨y, _, rfl⟩; exact y.property, t.finite_toSet.image _,
    (parallelClass_le_iff M e (span M _)).mp (ht.trans ?_)⟩
  apply Finset.sup_le
  intro y hy
  exact M.closure_subset_closure (singleton_subset_iff.mpr (mem_image_of_mem _ hy))

end Flat

namespace Geometric
universe u
variable {L : Type u} [CompleteLattice L]

/-- Compactness is reflected by an order isomorphism, even across universes. -/
theorem compact_of_orderIso {K : Type*} [CompleteLattice K] (e : L ≃o K)
    {a : L} (h : IsCompactElement (e a)) : IsCompactElement a := by
  classical
  apply (isCompactElement_iff_exists_le_sSup_of_le_sSup _).mpr
  intro S hs
  have he : e a ≤ sSup (e '' S) := by
    rw [sSup_image, ← e.map_sSup]
    exact e.monotone hs
  obtain ⟨t, ht, ha⟩ := (isCompactElement_iff_exists_le_sSup_of_le_sSup _).mp h _ he
  refine ⟨t.image e.symm, ?_, e.le_iff_le.mp (ha.trans ?_)⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨z, hz, rfl⟩ := ht hy
    simpa using hz
  · apply Finset.sup_le
    intro y hy
    simpa using e.monotone (Finset.le_sup (f := id) (Finset.mem_image_of_mem e.symm hy))

variable (L) [IsAtomistic L] [IsUpperModularLattice L]

/-- Among complete atomistic upper-semimodular lattices, compact atoms
characterize the flat orders of simple finitary matroids. -/
theorem compact_atoms_iff_flats :
    (∀ p : Atom L, IsCompactElement p.val) ↔
      ∃ (α : Type u) (M : _root_.Matroid α), IsSimple M ∧ M.Finitary ∧ Nonempty (L ≃o Flat M) := by
  constructor
  · intro hc
    have h := (finiteCharacter_iff L).mpr hc
    exact ⟨Atom L, ofFiniteCharacter L h, simple_ofFiniteCharacter L h,
      inferInstance, ⟨incidenceIso L h⟩⟩
  · rintro ⟨α, M, _, hf, ⟨e⟩⟩ p
    exact compact_of_orderIso e ((Flat.finitary_iff_compact_atoms M).mp hf (atomEquiv e p))

/-- A specified identification with a simple matroid's flats lifts uniquely
from the atom-incidence realization to the actual labelled ground. -/
theorem unique_incidence_lift (h : (exchangeClosure L).FiniteCharacter)
    {α : Type*} {M : _root_.Matroid α} [IsSimple M] (e : L ≃o Flat M) :
    ∃! g : GroundIso (ofFiniteCharacter L h) M, g.flats = (incidenceIso L h).symm.trans e := by
  let f := (incidenceIso L h).symm.trans e
  let g := Flat.simpleLift f
  exact ⟨g.val, g.property, fun g' hg ↦ congrArg Subtype.val
    ((Flat.unique_lift f).elim ⟨g', hg⟩ g)⟩

end Geometric
end Applications.Matroid
