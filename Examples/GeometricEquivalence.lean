import Applications.Matroid.GeometricEquivalence
import Examples.GeometricMatroids

/-! # Ground permutations, coherence and the limits of relabelling -/
set_option autoImplicit false
set_option warningAsError true

open Set Applications.Matroid Examples.MatroidPresentations Examples.GeometricMatroids
noncomputable section
namespace Examples.GeometricEquivalence

def triangle : SimpleObject := { ambient := Fin 3, matroid := u23 }

/-- Uniform independence is invariant under every ground permutation. -/
def permute (p : Equiv.Perm u23.E) : GroundIso u23 u23 where
  equiv := p
  indep X := by
    have hu (I : Set (Fin 3)) : u23.Indep I ↔ I ⊆ univ ∧ I.ncard ≤ 2 := uniform_indep _ _ _ _
    rw [hu, hu]
    simp only [subset_univ, true_and, ncard_image_of_injective _ Subtype.val_injective,
      ncard_image_of_injective _ p.injective]

def swap (i j : Fin 3) : GroundIso u23 u23 :=
  permute (Equiv.swap ⟨i, by trivial⟩ ⟨j, by trivial⟩)

example : (swap 0 1).flats ≠ OrderIso.refl _ := by
  intro h
  have he := (swap 0 1).flats_point ⟨0, by trivial⟩
  rw [h] at he
  have hh := congrArg (Flat.carrier u23) he
  change ({0} : Set (Fin 3)) = {((swap 0 1).equiv ⟨0, by trivial⟩).val} at hh
  simp [swap, permute] at hh

/-- The first swap sends zero to one and the second sends one to two. -/
example : ((swap 0 1).flats.trans (swap 1 2).flats) (u23Point 0) = u23Point 2 := by
  rw [← GroundIso.flats_trans, u23Point, GroundIso.flats_point]
  simp [GroundIso.trans, swap, permute, u23Point]


example : (geometricEquivalence.unitIso.hom.app triangle : GroundIso u23 (Flat.simplify u23)).flats =
    u23Flats := Flat.reconstruction_flats

example : (geometricEquivalence.inverse.obj
    ({ carrier := Set (Fin 0) } : GeometricObject)).matroid.E = ∅ := by
  change (Geometric.matroid (Set (Fin 0))).E = ∅
  apply eq_empty_iff_forall_notMem.mpr
  intro p _
  exact p.property.ne_bot (Subsingleton.elim _ _)

/-- A bijection sending the free basis to a dependent triple in U₂,₃. -/
example : ∃ e : (Matroid.freeOn (univ : Set (Fin 3))).E ≃ u23.E,
    ∃ X : Set (Matroid.freeOn (univ : Set (Fin 3))).E,
      (Matroid.freeOn (univ : Set (Fin 3))).Indep (Subtype.val '' X) ∧
        ¬ u23.Indep (Subtype.val '' (e '' X)) := by
  refine ⟨Equiv.refl _, univ, Matroid.freeOn_indep (subset_univ _), ?_⟩
  change ¬ u23.Indep (Subtype.val '' (id '' (univ : Set u23.E)))
  rw [image_id, image_univ, Subtype.range_val]
  change ¬ u23.Indep univ
  simp [u23, uniform_indep, Set.ncard_univ]

/-- The same one-point geometry with two extra ambient labels. -/
def addOutside : GroundIso (Matroid.freeOn (univ : Set Unit))
    (Matroid.freeOn ({0} : Set (Fin 3))) where
  equiv := {
    toFun := fun _ ↦ ⟨0, rfl⟩
    invFun := fun _ ↦ ⟨(), trivial⟩
    left_inv := fun _ ↦ Subsingleton.elim _ _
    right_inv := fun y ↦ Subtype.ext (show y.val = 0 from y.property).symm }
  indep X := by
    rw [Matroid.freeOn_indep_iff, Matroid.freeOn_indep_iff]
    exact iff_of_true (by rintro _ ⟨y, _, rfl⟩; exact y.property) (subset_univ _)

example : Flat.carrier _ (addOutside.flats ⊤) = {0} := by
  rw [OrderIso.map_top, Flat.carrier_top]
  rfl

end Examples.GeometricEquivalence
