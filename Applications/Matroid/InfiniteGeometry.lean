import Applications.Matroid.FlatLifts

/-! # Realizability of infinite geometric lattices

An arbitrary realization supplies the exchange closure on atoms by pulling
back along one nonloop representative per parallel class. This gives maximal
extension without any compactness requirement.
-/
set_option autoImplicit false
set_option warningAsError true

open Set
namespace Applications.Matroid.Geometric
universe u
variable {L : Type u} {α : Type*} [CompleteLattice L] {M : _root_.Matroid α}

/-- Choose representatives in a possibly nonsimple realization. Their generated
closure depends only on atom incidence. -/
theorem exists_representatives (e : L ≃o Flat M) :
    ∃ r : Atom L → α, (M.comap r).E = univ ∧ ∀ X, (M.comap r).closure X = below L (joinAtoms L X) := by
  choose r hr using fun p : Atom L ↦ Flat.parallelClass_surjective M (atomEquiv e p)
  refine ⟨fun p ↦ (r p).val, eq_univ_of_forall (fun p ↦ (r p).property.mem_ground), fun X ↦ ?_⟩
  have hj : Flat.span M ((fun p ↦ (r p).val) '' X) = e (joinAtoms L X) := by
    rw [← Flat.join_classes, ← join_atomEquiv]
    have he : Flat.classes M ((fun p ↦ (r p).val) '' X) = Flat.parallelClass M '' (r '' X) := by
      unfold Flat.classes
      congr 1
      rw [← image_image]
      exact preimage_image_eq _ Subtype.val_injective
    rw [he, image_image]
    simp only [hr]
  ext p
  rw [_root_.Matroid.comap_closure_eq, mem_preimage]
  change (r p).val ∈ Flat.carrier M (Flat.span M _) ↔ p.val ≤ joinAtoms L X
  rw [hj, ← Flat.parallelClass_le_iff, hr]
  exact e.le_iff_le

variable (L) [IsAtomistic L] [IsUpperModularLattice L]

/-- Even a realization with loops and parallel copies forces maximal extension. -/
theorem maximalExtension_of_flats (e : L ≃o Flat M) :
    (exchangeClosure L).MaximalExtension := by
  obtain ⟨r, hg, hc⟩ := exists_representatives e
  exact (exchangeClosure L).maximalExtension_iff.mpr ⟨M.comap r, hg, funext hc⟩

theorem maximalExtension_iff_simple_flats :
    (exchangeClosure L).MaximalExtension ↔
      ∃ (α : Type u) (M : _root_.Matroid α), IsSimple M ∧ Nonempty (L ≃o Flat M) := by
  constructor
  · exact fun h ↦ ⟨Atom L, ofMaximal L h, simple_ofMaximal L h, ⟨maximalIncidenceIso L h⟩⟩
  · rintro ⟨α, M, _, ⟨e⟩⟩
    exact maximalExtension_of_flats L e

theorem maximalExtension_iff_flats :
    (exchangeClosure L).MaximalExtension ↔
      ∃ (α : Type u) (M : _root_.Matroid α), Nonempty (L ≃o Flat M) := by
  constructor
  · intro h
    obtain ⟨α, M, _, he⟩ := (maximalExtension_iff_simple_flats L).mp h
    exact ⟨α, M, he⟩
  · rintro ⟨α, M, ⟨e⟩⟩
    exact maximalExtension_of_flats L e

/-- A specified identification with a simple matroid's flats lifts uniquely
from the atom-incidence realization to the actual labelled ground. -/
theorem unique_maximal_incidence_lift (h : (exchangeClosure L).MaximalExtension)
    {α : Type*} {M : _root_.Matroid α} [IsSimple M] (e : L ≃o Flat M) :
    ∃! g : GroundIso (ofMaximal L h) M, g.flats = (maximalIncidenceIso L h).symm.trans e := by
  let f := (maximalIncidenceIso L h).symm.trans e
  let g := Flat.simpleLift f
  exact ⟨g.val, g.property, fun g' hg ↦ congrArg Subtype.val
    ((Flat.unique_lift f).elim ⟨g', hg⟩ g)⟩

end Applications.Matroid.Geometric
