import Applications.Matroid.FieldRepresentation

/-! # Ordered basis replacements and agreement near a basis -/
set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.FieldPlucker
open Set Coefficients
variable {k E : Type*} [CommGroupWithZero k] [NullRelation k] [Tract k] {r : ℕ} {p q : PluckerCoordinates k E r}

/-- Agreement on the basis and all its single replacements, independently of ordering. -/
def AgreeNear (p q : PluckerCoordinates k E r) (B : Set E) : Prop :=
  ∀ x, (range x \ B).ncard ≤ 1 → p x = q x

theorem AgreeNear.symm {B : Set E} (h : AgreeNear p q B) : AgreeNear q p B :=
  fun x hx ↦ (h x hx).symm

theorem eq_of_not_injective (p : PluckerCoordinates k E r) {x : Fin r → E}
    (h : ¬ Function.Injective x) : p x = 0 := by
  by_contra hn
  exact h (p.injective_of_ne_zero hn)

/-- A tuple inside the range of one tuple of agreement either repeats an entry
or is a permutation of that tuple. The signs on both sides change together. -/
theorem eq_of_range_subset {x y : Fin r → E} (h : p y = q y)
    (hs : range x ⊆ range y) : p x = q x := by
  by_cases hx : Function.Injective x
  · choose f hf using fun i ↦ hs (mem_range_self i)
    have hi : Function.Injective f := by
      intro i j hij
      apply hx
      rw [← hf i, ← hf j, hij]
    let σ := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hi)
    have he : y ∘ σ = x := funext hf
    cases r with
    | zero => rwa [Subsingleton.elim x y]
    | succ n =>
      rw [← he]
      exact tuple_perm_eq p q h σ
  · rw [eq_of_not_injective p hx, eq_of_not_injective q hx]

theorem agreeNear_of_update {b : Fin r → E} (hb : p b ≠ 0) (he : p b = q b)
    (hu : ∀ i e, p (Function.update b i e) = q (Function.update b i e)) :
    AgreeNear p q (range b) := by
  intro x hx
  by_cases hi : Function.Injective x
  case neg => rw [eq_of_not_injective p hi, eq_of_not_injective q hi]
  by_cases hs : range x ⊆ range b
  · exact eq_of_range_subset he hs
  obtain ⟨e,hx',he'⟩ := not_subset.mp hs
  have hn : ¬ range b ⊆ range x := by
    intro h
    apply hs
    exact (eq_of_subset_of_ncard_le h (by
      rw [ncard_range_of_injective hi, ncard_range_of_injective (p.injective_of_ne_zero hb)])).symm.subset
  obtain ⟨_,⟨i,rfl⟩,hi'⟩ := not_subset.mp hn
  apply eq_of_range_subset (hu i e)
  intro a ha
  by_cases hab : a ∈ range b
  · obtain ⟨j,rfl⟩ := hab
    have hji : j ≠ i := fun h ↦ hi' (h ▸ ha)
    exact ⟨j, Function.update_of_ne hji _ _⟩
  · have h := (ncard_le_one_iff (finite_range x).sdiff).mp hx ⟨ha,hab⟩ ⟨hx',he'⟩
    exact ⟨i, (Function.update_self _ _ _).trans h.symm⟩

end Applications.Matroid.FieldPlucker
