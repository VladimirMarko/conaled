import Applications.Matroid.FinitaryGeometry
import Examples.GeometricMatroids

/-! Infinite Boolean geometry, the three-point line and an infinite circuit. -/

set_option autoImplicit false
set_option warningAsError true

namespace Examples.FinitaryGeometry
open Set Applications.Matroid

theorem boolean_character : (Geometric.exchangeClosure (Set ℕ)).FiniteCharacter :=
  (Geometric.finiteCharacter_iff _).mpr (fun p ↦ p.property.isCompactElement_of_frame)

noncomputable def booleanMatroid := Geometric.ofFiniteCharacter (Set ℕ) boolean_character

example : booleanMatroid.Finitary := by unfold booleanMatroid; infer_instance
noncomputable example : Set ℕ ≃o Flat booleanMatroid := Geometric.incidenceIso _ boolean_character

example (X : Set (Geometric.Atom (Set ℕ))) : booleanMatroid.closure X = X := by
  rw [booleanMatroid, Geometric.closure_ofFiniteCharacter]
  ext p
  obtain ⟨n, hn⟩ := Set.isAtom_iff.mp p.property
  change p.val ⊆ sSup (Subtype.val '' X) ↔ p ∈ X
  constructor
  · intro h
    obtain ⟨_, ⟨q, hq, rfl⟩, hmem⟩ := Set.mem_sUnion.mp (h (by rw [hn]; exact mem_singleton n))
    have hpq : p.val ≤ q.val := by rw [hn]; exact singleton_subset_iff.mpr hmem
    rwa [Subtype.ext ((q.property.le_iff_eq p.property.ne_bot).mp hpq)]
  · intro h
    exact le_sSup (mem_image_of_mem _ h)

open Examples.MatroidPresentations

theorem line_character : (Geometric.exchangeClosure (Flat u23)).FiniteCharacter :=
  (Geometric.finiteCharacter_iff _).mpr ((Flat.finitary_iff_compact_atoms u23).mp inferInstance)

example : Geometric.ofFiniteCharacter (Flat u23) line_character = Geometric.matroid (Flat u23) :=
  Geometric.ofFiniteCharacter_eq_matroid _ _

example : Geometric.ofFiniteCharacter (Flat u23) line_character =
    (u23.comap (Subtype.val : u23.E → Fin 3)).mapEquiv (Flat.groundEquivAtoms u23) :=
  Flat.reconstruct_of_finiteCharacter u23 _

example (e : Flat u23 ≃o Flat u23) :
    ∃! g : GroundIso (Geometric.ofFiniteCharacter (Flat u23) line_character) u23,
      g.flats = (Geometric.incidenceIso _ line_character).symm.trans e :=
  Geometric.unique_incidence_lift _ _ e

/-- Every singleton is a basis of the rank-one matroid on the natural numbers. -/
def parallelLine := (Matroid.freeOn (univ : Set Unit)).comap (fun _ : ℕ ↦ ())

theorem singleton_base (n : ℕ) : parallelLine.IsBase {n} := by
  rw [Matroid.isBase_iff_maximal_indep]
  refine ⟨by simp [parallelLine, Matroid.comap_indep_iff], ?_⟩
  intro I hI hn x hx
  exact (Matroid.comap_indep_iff.mp hI).2 hx (hn (mem_singleton n)) rfl

def infiniteCircuit := parallelLine✶

theorem indep_iff (I : Set ℕ) : infiniteCircuit.Indep I ↔ I ≠ univ := by
  rw [infiniteCircuit, Matroid.dual_indep_iff_exists']
  constructor
  · rintro ⟨_, B, hB, h⟩ rfl
    have hb : B = ∅ := by simpa using h
    have := (Matroid.isBase_iff_maximal_indep.mp hB).2 (singleton_base 0).indep
      (by simp [hb] : B ⊆ {0})
    simp [hb] at this
  · intro h
    obtain ⟨n, hn⟩ := not_forall.mp (fun hall ↦ h (Set.eq_univ_of_forall hall))
    exact ⟨by simp [parallelLine], {n}, singleton_base n, by simpa using hn⟩

theorem circuit : infiniteCircuit.IsCircuit univ := by
  rw [Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep]
  refine ⟨⟨by simp [indep_iff], by simp [infiniteCircuit, parallelLine]⟩, ?_⟩
  intro n _
  exact (indep_iff _).mpr (fun h ↦ (show n ∉ univ \ ({n} : Set ℕ) by simp) (h.symm ▸ mem_univ n))

theorem not_finitary : ¬ infiniteCircuit.Finitary :=
  fun h ↦ Set.infinite_univ (Matroid.finitary_iff_forall_isCircuit_finite.mp h _ circuit)

theorem finite_closure {X : Set ℕ} (hf : X.Finite) : infiniteCircuit.closure X = X := by
  have hi : infiniteCircuit.Indep X := (indep_iff X).mpr (fun h ↦ infinite_univ (h ▸ hf))
  refine Subset.antisymm (fun x hx ↦ ?_) (infiniteCircuit.subset_closure X hi.subset_ground)
  exact (hi.mem_closure_iff'.mp hx).2 ((indep_iff _).mpr (fun h ↦ infinite_univ (h ▸ hf.insert x)))

instance : IsSimple infiniteCircuit where
  closure_empty := finite_closure finite_empty
  closure_singleton x _ := finite_closure (finite_singleton x)

example : ¬ (Geometric.exchangeClosure (Flat infiniteCircuit)).FiniteCharacter :=
  fun hc ↦ not_finitary ((Flat.finitary_iff_compact_atoms _).mpr
    ((Geometric.finiteCharacter_iff _).mp hc))

/-- This order has a simple realization, but no finitary realization on any ground. -/
theorem no_finitary_realization {α : Type*} (M : Matroid α) [M.Finitary]
    (e : Flat infiniteCircuit ≃o Flat M) : False :=
  not_finitary ((Flat.finitary_iff_compact_atoms _).mpr fun p ↦
    Geometric.compact_of_orderIso e ((Flat.finitary_iff_compact_atoms M).mp inferInstance
      (Geometric.atomEquiv e p)))

end Examples.FinitaryGeometry
