import Applications.Matroid.Simplification
import Examples.MatroidPresentations
import Mathlib.Tactic.FinCases

/-! Boolean and non-distributive geometric lattices, reconstruction of U₂,₃,
and preservation of ground membership in an ambient type. -/
set_option autoImplicit false
set_option warningAsError true

namespace Examples.GeometricMatroids
open Set Applications.Matroid Examples.MatroidPresentations

/-- The Boolean lattice supplies the geometric axioms directly. -/
noncomputable def booleanFlats : Set (Fin 2) ≃o Flat (Geometric.matroid (Set (Fin 2))) :=
  Geometric.flatsIso _

example : IsSimple (Geometric.matroid (Set (Fin 2))) := inferInstance

example (X : Set (Geometric.Atom (Set (Fin 2)))) :
    (Geometric.matroid (Set (Fin 2))).closure X =
      Geometric.below _ (Geometric.joinAtoms _ X) := Geometric.closure_eq _ X

def booleanAtom (i : Fin 2) : Geometric.Atom (Set (Fin 2)) :=
  ⟨{i}, Set.isAtom_singleton i⟩

example : booleanAtom 1 ∉ (Geometric.matroid (Set (Fin 2))).closure {booleanAtom 0} := by
  rw [Geometric.closure_eq, Geometric.join_singleton]
  change ¬ ({1} : Set (Fin 2)) ⊆ {0}
  simp

example : (Geometric.matroid (Set (Fin 0))).E = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro p _
  have h : p.val = ⊥ := Subsingleton.elim _ _
  exact p.property.ne_bot h

private theorem pair_indep (i j : Fin 3) : u23.Indep {i, j} := by
  rw [u23, uniform_indep]
  refine ⟨subset_univ _, ?_⟩
  exact (ncard_insert_le i {j}).trans (by simp)

instance : IsSimple u23 where
  closure_empty := by
    ext x
    rw [u23.empty_indep.mem_closure_iff']
    simp only [mem_empty_iff_false, iff_false, not_and, not_forall, not_false_eq_true,
      insert_empty_eq]
    intro _
    simpa using pair_indep x x
  closure_singleton := by
    intro e _
    have he : u23.Indep {e} := by simpa using pair_indep e e
    ext x
    rw [he.mem_closure_iff']
    constructor
    · intro h; exact h.2 (pair_indep x e)
    · intro h; exact ⟨by trivial, fun _ ↦ h⟩

noncomputable def u23Flats : Flat u23 ≃o Flat (Geometric.matroid (Flat u23)) :=
  Geometric.flatsIso _

example : Flat.restore u23 = u23 := Flat.restore_eq _

/-- Reconstruction agrees with the existing rank-to-matroid route. -/
example : (RankPresentation.ofMatroid (Flat.restore u23)).matroid = u23 := by simp

/-- The flat consisting of one labelled element of U₂,₃. -/
noncomputable def u23Point (i : Fin 3) : Flat u23 := Flat.point _ ⟨i, by trivial⟩

private theorem pair_closure : u23.closure {1, 2} = univ := by
  ext x
  rw [(pair_indep 1 2).mem_closure_iff']
  change (x ∈ (univ : Set (Fin 3)) ∧
    (u23.Indep (insert x {1, 2}) → x ∈ ({1, 2} : Set (Fin 3)))) ↔ x ∈ univ
  fin_cases x <;> norm_num [u23, uniform_indep, Set.ncard_insert_of_notMem]

private theorem sup_points : u23Point 1 ⊔ u23Point 2 = ⊤ := by
  apply Flat.ext
  rw [Flat.sup_eq_span, Flat.carrier_span]
  change u23.closure ({1} ∪ {2}) = univ
  simpa only [singleton_union] using pair_closure

private theorem inf_points {i j : Fin 3} (h : i ≠ j) : u23Point i ⊓ u23Point j = ⊥ := by
  apply Flat.ext
  rw [Flat.carrier_inf, Flat.simple_carrier_bot]
  change ({i} : Set (Fin 3)) ∩ {j} = ∅
  simp [h]

/-- The flat lattice of U₂,₃ is geometric and fails distributivity. -/
theorem u23_nondistributive :
    u23Point 0 ⊓ (u23Point 1 ⊔ u23Point 2) ≠
      (u23Point 0 ⊓ u23Point 1) ⊔ (u23Point 0 ⊓ u23Point 2) := by
  rw [sup_points, inf_top_eq, inf_points (by decide : (0 : Fin 3) ≠ 1),
    inf_points (by decide : (0 : Fin 3) ≠ 2), bot_sup_eq]
  exact Flat.point_ne_bot _ _

example : IsAtomistic (Flat u23) := inferInstance
example : IsUpperModularLattice (Flat u23) := inferInstance
example : Finite (Flat u23) := inferInstance

/-- The reconstruction keeps the outside ambient elements outside the ground. -/
instance : IsSimple (Matroid.freeOn ({0} : Set (Fin 3))) where
  closure_empty := by simp
  closure_singleton := by
    intro e he
    simpa using inter_eq_self_of_subset_left (singleton_subset_iff.mpr he)

example : (Flat.restore (Matroid.freeOn ({0} : Set (Fin 3)))).E = {0} := by simp
example : ¬ (Flat.restore (Matroid.freeOn ({0} : Set (Fin 3)))).Indep {2} := by simp

/-- Non-simple controls from the presentation task remain available. -/
example : Nonempty (Flat (parallel : Matroid (Fin 1)) ≃o Flat (parallel : Matroid (Fin 2))) :=
  ⟨parallelFlatsIso⟩

example : Nonempty (Flat (Matroid.loopyOn (univ : Set (Fin 1))) ≃o
    Flat (Matroid.loopyOn (univ : Set (Fin 2)))) := ⟨loopFlatsIso _ _⟩

open Applications.Matroid.Flat

theorem simplify_loopy {α : Type*} [Finite α] (E : Set α) :
    (simplify (Matroid.loopyOn E)).E = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p _
  obtain ⟨x, rfl⟩ := parallelClass_surjective _ p
  exact x.property.not_isLoop (by
    change x.val ∈ (Matroid.loopyOn E).closure ∅
    rw [Matroid.loopyOn_closure_eq]
    exact x.property.mem_ground)

example : (simplify (Matroid.loopyOn (∅ : Set (Fin 2)))).E = ∅ := simplify_loopy _

example : simplify u23 =
    (u23.comap Subtype.val).mapEquiv (groundEquivAtoms u23) := reconstruct _

example : classes (parallel : Matroid (Fin 2)) univ =
    {parallelClass parallel ⟨0, by
      exact ⟨by simp [Matroid.IsLoop, Matroid.loops, parallel_closure], by trivial⟩⟩} := by
  ext p
  obtain ⟨x, rfl⟩ := parallelClass_surjective _ p
  rw [mem_singleton_iff, parallelClass_eq_iff, parallel_closure]
  exact iff_of_true ⟨x, mem_univ _, rfl⟩ (singleton_nonempty _)

/-- Zero is a loop. Both positive labels map to the same free element. -/
noncomputable def mixed : Matroid (Fin 3) :=
  (Matroid.uniqueBaseOn {true} univ).comap (fun i ↦ decide (i ≠ 0))

example : mixed.IsLoop 0 := by
  simp [mixed, Matroid.IsLoop, Matroid.loops, Matroid.comap_closure_eq]

private theorem positive_nonloop (i : Fin 3) (hi : i ≠ 0) : mixed.IsNonloop i := by
  constructor
  · simp [mixed, Matroid.IsLoop, Matroid.loops, Matroid.comap_closure_eq, hi]
  · simp [mixed, hi]

example : parallelClass mixed ⟨1, positive_nonloop 1 (by decide)⟩ =
    parallelClass mixed ⟨2, positive_nonloop 2 (by decide)⟩ := by
  rw [parallelClass_eq_iff]
  simp [mixed, Matroid.comap_closure_eq]

example : carrier mixed ((simplifyFlats mixed).symm ⊥) = {0} := by
  rw [simplifyFlats_symm_carrier, simple_carrier_bot, preimage_empty, image_empty, union_empty]
  ext i
  simp [mixed, Matroid.loops, Matroid.comap_closure_eq]

example : (simplify mixed).eRk (classes mixed {0, 1, 2}) = mixed.eRk {1} := by
  rw [simplify_rank, ← mixed.eRk_closure_eq, ← mixed.eRk_closure_eq {1}]
  simp [mixed, Matroid.comap_closure_eq]

end Examples.GeometricMatroids
