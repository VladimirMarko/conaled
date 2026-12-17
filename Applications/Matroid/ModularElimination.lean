import Applications.Matroid.ModularCircuitSupport

/-! # Modular elimination for primitive families of circuit vectors -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid
open Set Function Coefficients CircuitUnion
variable {E F : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
  {X : Set (E → F)} {u w : E → F} {v : E → E → F} {S : Set E} {z : E} {m : ℕ}

/-- A primary vector and one auxiliary vector per eliminated label. -/
def circuitUnion (u : E → F) (v : E → E → F) (S : Set E) :=
  support u ∪ ⋃ y ∈ S, support (v y)

/-- Index auxiliary circuits by their distinct private pivots in the
primary circuit. The primary has its own private label z. -/
structure EliminationData (X : Set (E → F)) (u : E → F) (v : E → E → F)
    (S : Set E) (z : E) : Prop where
  primary : u ∈ X
  auxiliary : ∀ y ∈ S, v y ∈ X
  outstanding : z ∈ support u
  outside : ∀ y ∈ S, z ∉ support (v y)
  common : S ⊆ support u
  opposite : ∀ y ∈ S, v y y = Tract.epsilon * u y
  private_pivot : ∀ y ∈ S, ∀ i ∈ S, i ≠ y → i ∉ support (v y)


/-- Modularity is measured in the lattice of unions of supports. -/
structure ModularFamily (X : Set (E → F)) (u : E → F) (v : E → E → F)
    (S : Set E) (z : E) : Prop extends EliminationData X u v S z where
  modular : Height (CircuitFamily.IsSupport X) (circuitUnion u v S) (S.ncard + 1)

theorem EliminationData.pivot (h : EliminationData X u v S z) {y : E} (hy : y ∈ S) :
    y ∈ support (v y) := by
  rw [mem_support,h.opposite y hy]
  exact mul_ne_zero Tract.epsilon_ne_zero (h.common hy)

theorem EliminationData.fresh (h : EliminationData X u v S z) : z ∉ S :=
  fun hz => h.outside z hz (h.pivot hz)

open Classical in
/-- In each coordinate, sum the primary and all auxiliary entries
against the output. The unused z slot holds the opposite output term,
and the extra summand holds the primary term. -/
def eliminationTerms (u : E → F) (v : E → E → F) (S : Set E) (z : E) (w : E → F)
    (i : E) : E ⊕ Unit → F :=
  Sum.elim (fun y => if y = z then Tract.epsilon * w i else if y ∈ S then v y i else 0)
    (fun _ => u i)

variable [Fintype E]

/-- Test families of size strictly less than m, counting the primary. -/
def ModularElimination (X : Set (E → F)) (m : ℕ) : Prop :=
  ∀ ⦃u v S z⦄, ModularFamily X u v S z → S.ncard + 1 < m →
    ∃ w ∈ X, (∀ i ∈ S, w i = 0) ∧ ∀ i, NullFamily (eliminationTerms u v S z w i)

theorem elimination_eq (he : ∀ i, NullFamily (eliminationTerms u v S z w i))
    {i : E} (hi : ∀ y ∈ S, i ∉ support (v y)) : w i = u i := by
  classical
  have ht := (Tract.nullFamily_pair_iff (eliminationTerms u v S z w i)
    (show (Sum.inr () : E ⊕ Unit) ≠ Sum.inl z by simp) (by
      rintro (y|a) h₁ h₂
      · have hy : y ≠ z := by grind
        by_cases hs : y ∈ S
        · simp [eliminationTerms,hy,hs,notMem_support.mp (hi _ hs)]
        simp [eliminationTerms,hy,hs]
      · cases a; contradiction)).mp (he i)
  simp only [eliminationTerms,Sum.elim_inl,ite_true,Sum.elim_inr] at ht
  exact mul_left_cancel₀ Tract.epsilon_ne_zero ht

theorem elimination_support (he : ∀ i, NullFamily (eliminationTerms u v S z w i)) :
    support w ⊆ circuitUnion u v S := by
  intro i hi
  by_contra hn
  have hv : ∀ y ∈ S, i ∉ support (v y) :=
    fun y hy h => hn (Or.inr (mem_biUnion hy h))
  exact hn (Or.inl (show u i ≠ 0 from (elimination_eq he hv) ▸ (show w i ≠ 0 from hi)))

namespace ModularElimination
variable (f : CircuitFamily X) (h : ModularElimination X m) (hm : 3 ≤ m)
include f h hm

theorem support_pair {C D : Set E} {e : E} (hc : CircuitFamily.IsSupport X C)
    (hd : CircuitFamily.IsSupport X D) (hne : C ≠ D) (he : e ∈ C ∩ D)
    (ht : Height (CircuitFamily.IsSupport X) (C ∪ D) 2) :
    ∃ K, CircuitFamily.IsSupport X K ∧ K ⊆ (C ∪ D) \ {e} := by
  classical
  obtain ⟨z,hz,hz'⟩ := not_subset.mp (fun hs => hne (f.antichain hc hd hs))
  obtain ⟨u,hu,rfl⟩ := hc
  obtain ⟨b,hb,rfl⟩ := hd
  let a := Units.mk0 (Tract.epsilon * u e / b e)
    (div_ne_zero (mul_ne_zero Tract.epsilon_ne_zero he.1) he.2)
  let v := fun _ : E => fun i => a.val * b i
  have hs (y) : support (v y) = support b := by ext; simp [v,mem_support,a.ne_zero]
  have hg : ModularFamily X u v {e} z := by
    refine ⟨⟨hu,fun _ _ => f.scale _ hb a,hz,by simp [hs,hz'],singleton_subset_iff.mpr he.1,
      ?_,by simp⟩,?_⟩
    · rintro y rfl
      exact div_mul_cancel₀ _ he.2
    · simpa [circuitUnion,hs] using ht
  obtain ⟨w,hw,hwz,hnull⟩ := h hg (by rw [ncard_singleton]; omega)
  refine ⟨support w,⟨w,hw,rfl⟩,subset_sdiff_singleton ?_ (notMem_support.mpr (hwz e rfl))⟩
  simpa [circuitUnion,hs] using elimination_support hnull

def presentation : CircuitEliminationPresentation E :=
  CircuitUnion.presentation (CircuitFamily.IsSupport X) (fun _ => f.nonempty) (fun _ _ => f.antichain)
    (fun _ _ _ => support_pair f h hm)

theorem signature : IsSignature (presentation f h hm).matroid.IsCircuit X where
  supports C := ((presentation f h hm).matroid_isCircuit C).symm
  scale := f.scale
  proportional _ hu _ hv he := f.minimal _ hu _ hv he.subset

end ModularElimination
end Applications.Matroid
