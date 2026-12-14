import Applications.Matroid.FlatLifts
import Examples.GeometricEquivalence

/-! # Multiplicity obstructions and invisible permutations -/
set_option autoImplicit false
set_option warningAsError true

noncomputable section
open Set Applications.Matroid Applications.Matroid.Flat Examples.MatroidPresentations
namespace Examples.MatroidFlatLifts

/-- The two positive labels are copies of the second point. -/
def label (i : Fin 3) := decide (i ≠ 0)

abbrev freePair := Matroid.freeOn (univ : Set Bool)
abbrev doubled := freePair.comap label

theorem covers : freePair.E ⊆ range label := by
  rintro (_ | _) _
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

def flip : GroundIso freePair freePair where
  equiv := Equiv.swap ⟨false, trivial⟩ ⟨true, trivial⟩
  indep _ := iff_of_true (Matroid.freeOn_indep (subset_univ _))
    (Matroid.freeOn_indep (subset_univ _))

def duplicateFlats := comapFlats freePair label covers

def exchange : Flat doubled ≃o Flat doubled :=
  (duplicateFlats.symm.trans flip.flats).trans duplicateFlats

def element (i : Fin 3) : doubled.E := ⟨i, trivial⟩

theorem exchange_positive (i : Fin 3) (hi : i ≠ 0) :
    exchange (supportFlat doubled (element i)) = supportFlat doubled (element 0) := by
  have h : flip.equiv ⟨label i, trivial⟩ = ⟨label 0, trivial⟩ := by
    simp [flip, label, hi]
    exact Equiv.swap_apply_right _ _
  rw [← comapFlats_support _ _ covers (element i), ← comapFlats_support _ _ covers (element 0)]
  change duplicateFlats (flip.flats (duplicateFlats.symm
    (duplicateFlats (supportFlat freePair ⟨label i, trivial⟩)))) =
      duplicateFlats (supportFlat freePair ⟨label 0, trivial⟩)
  rw [OrderIso.symm_apply_apply, supportFlat_map, h]

theorem no_exchange : ¬ Nonempty (Lift exchange) := by
  rintro ⟨g⟩
  have hz (i : Fin 3) (hi : i ≠ 0) : g.val.equiv (element i) = element 0 := by
    have he := (lift_support exchange g (element i)).trans (exchange_positive i hi)
    have hm := (supportFlat_le (g.val.equiv (element i)) _).mp he.le
    change (g.val.equiv (element i)).val ∈ doubled.closure {0} at hm
    apply Subtype.ext
    simpa [doubled, freePair, Matroid.comap_closure_eq, label, element] using hm
  have he := g.val.equiv.injective ((hz 1 (by decide)).trans (hz 2 (by decide)).symm)
  exact (by decide : (1 : Fin 3) ≠ 2) (congrArg Subtype.val he)

theorem unequal_multiplicity :
    ∃ a : Geometric.Atom (Flat doubled),
      Nat.card (Fibre doubled a.val) ≠ Nat.card (Fibre doubled (exchange a.val)) := by
  by_contra! h
  exact no_exchange ((lift_iff_card exchange).mpr ⟨rfl, h⟩)

/-- Interchanging copies in the same fibre changes the ground permutation only. -/
def hiddenSwap : Kernel doubled :=
  liftOfSupport (OrderIso.refl _) (Equiv.swap (element 1) (element 2)) (by
    intro x
    have he : supportFlat doubled (element 1) = supportFlat doubled (element 2) :=
      exchange.injective ((exchange_positive 1 (by decide)).trans
        (exchange_positive 2 (by decide)).symm)
    by_cases h : x = element 1
    · subst x
      rw [Equiv.swap_apply_left]
      exact he.symm
    by_cases k : x = element 2
    · subst x
      rw [Equiv.swap_apply_right]
      exact he
    rw [Equiv.swap_apply_of_ne_of_ne h k]
    rfl)

example : hiddenSwap.val.equiv (element 1) ≠ element 1 := by
  change Equiv.swap (element 1) (element 2) (element 1) ≠ element 1
  rw [Equiv.swap_apply_left]
  exact fun h ↦ (by decide : (2 : Fin 3) ≠ 1) (congrArg Subtype.val h)

example : (kernelEquiv doubled).symm (kernelEquiv doubled hiddenSwap) = hiddenSwap :=
  Equiv.symm_apply_apply _ _

example : Subsingleton (Kernel u23) := unique_lift _

theorem loopy_lift {α β : Type*} [Finite α] [Finite β] (E : Set α) (D : Set β) :
    Nonempty (Lift (loopFlatsIso E D)) ↔ Nat.card E = Nat.card D := by
  rw [lift_iff_card, Nat.card_congr (bottomFibre _), Nat.card_congr (bottomFibre _)]
  have h (a : Geometric.Atom (Flat (Matroid.loopyOn E))) : False := by
    obtain ⟨x, rfl⟩ := parallelClass_surjective _ a
    apply x.property.not_isLoop
    change x.val ∈ (Matroid.loopyOn E).closure ∅
    rw [Matroid.loopyOn_closure_eq]
    exact x.property.mem_ground
  rw [and_iff_left (fun a ↦ (h a).elim)]
  simp [Matroid.loops]

example : Nonempty (Lift (loopFlatsIso (∅ : Set Bool) (∅ : Set (Fin 3)))) := by
  rw [loopy_lift]
  simp

example : (simpleLift (Examples.GeometricEquivalence.swap 0 1).flats).val =
    Examples.GeometricEquivalence.swap 0 1 := by
  let g := Examples.GeometricEquivalence.swap 0 1
  exact congrArg Subtype.val ((unique_lift g.flats).elim (simpleLift g.flats) ⟨g, rfl⟩)

end Examples.MatroidFlatLifts
