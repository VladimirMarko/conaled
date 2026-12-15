import Applications.Matroid.Distributive
import Examples.InfiniteGeometry

/-! # Distributive flats and obstructions to a power-set description -/
set_option autoImplicit false
set_option warningAsError true

namespace Examples.DistributiveFlats
open Set Applications.Matroid Examples.GeometricMatroids Examples.MatroidPresentations
open Examples.FinitaryGeometry Examples.InfiniteGeometry

example : ∃ (α : Type) (M : Matroid α), Nonempty (Set ℕ ≃o Flat M) :=
  (Geometric.flats_iff_inf_sSup _ inf_sup_left).mpr (fun _ _ ↦ inf_sSup_eq)

example : booleanMatroid = Matroid.freeOn booleanMatroid.E := by
  unfold booleanMatroid
  apply Flat.eq_freeOn_of_distributive
  intro F G H
  apply (Geometric.incidenceIso _ boolean_character).symm.injective
  simp only [OrderIso.map_inf, OrderIso.map_sup, inf_sup_left]

example (E : Set ℕ) : Flat.Distributive (Matroid.freeOn E) := by
  rw [Flat.distributive_iff_closure_union]
  intro X Y
  simp [union_inter_distrib_right]

theorem mixed_distributive : Flat.Distributive mixed := by
  rw [Flat.distributive_iff_closure_union]
  intro X Y
  simp only [mixed, Matroid.comap_closure_eq, Matroid.uniqueBaseOn_closure_eq,
    image_union, union_inter_distrib_right, preimage_union]
  ext
  simp only [mem_union]
  tauto

/-- The loop supplies no atom and the two parallel copies supply the same one. -/
example : let e := Flat.powersetIso mixed ((Flat.distributive_iff _).mp mixed_distributive)
    e (Flat.span mixed {0}) = ∅ ∧ e (Flat.span mixed {1}) = e (Flat.span mixed {2}) := by
  dsimp only
  constructor
  · have he : Flat.span mixed {0} = ⊥ := by
      apply Flat.ext
      rw [Flat.carrier_bot, Flat.carrier_span]
      simp [mixed, Matroid.comap_closure_eq]
    rw [he, OrderIso.map_bot]
    rfl
  · have he : Flat.span mixed {1} = Flat.span mixed {2} := by
      apply Flat.ext
      simp [mixed, Matroid.comap_closure_eq]
    rw [he]

example (X : Set (Fin 3)) :
    Flat.powersetIso mixed ((Flat.distributive_iff _).mp mixed_distributive)
      (Flat.span mixed X) = Flat.classes mixed X := Flat.powersetIso_span _ _ _

example : ¬ Flat.Distributive u23 :=
  fun h ↦ u23_nondistributive (h _ _ _)

example : ¬ Flat.Distributive infiniteCircuit :=
  fun h ↦ not_finitary (Flat.finitary_of_distributive _ h)

example : ¬ (∀ a : Closed, ∀ S : Set Closed, a ⊓ sSup S = ⨆ b ∈ S, a ⊓ b) := by
  intro h
  obtain ⟨α, M, ⟨e⟩⟩ := (Geometric.flats_iff_inf_sSup Closed inf_sup_left).mpr h
  exact no_realization M e

end Examples.DistributiveFlats
