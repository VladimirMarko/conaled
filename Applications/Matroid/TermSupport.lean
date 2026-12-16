import Applications.Matroid.GrassmannPlucker

/-! # Labels contributing nonzero products to a Plücker relation -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.PluckerCoordinates
open Set Coefficients
variable {F E : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F] {n : ℕ}
  (p : PluckerCoordinates F E (n+1)) (x : Fin (n+2) → E) (y : Fin n → E)

/-- The labels of the nonzero summands. This forgets multiplicities if
the long tuple repeats a label. -/
def termSupport : Set E := x '' {i | p.relationTerms x y i ≠ 0}

theorem term_ne_zero_iff (i : Fin (n+2)) :
    p.relationTerms x y i ≠ 0 ↔
      p.IsBase (range (x ∘ i.succAbove)) ∧ p.IsBase (insert (x i) (range y)) := by
  rw [← Fin.range_cons,isBase_range,isBase_range]
  simp [relationTerms,Tract.epsilon_ne_zero]

theorem term_count_eq (hx : Function.Injective x) :
    nonzeroCount (Finset.univ.val.map (p.relationTerms x y)) = (p.termSupport x y).ncard := by
  classical
  let s := Finset.univ.filter (fun i ↦ p.relationTerms x y i ≠ 0)
  have he : (s : Set (Fin (n+2))) = {i | p.relationTerms x y i ≠ 0} := by
    ext
    simp [s]
  rw [termSupport,← he,ncard_image_of_injective _ hx,ncard_coe_finset]
  unfold nonzeroCount
  rw [Multiset.countP_map]
  rfl

theorem mem_termSupport_iff (hx : Function.Injective x) (f : E) :
    f ∈ p.termSupport x y ↔
      f ∈ range x ∧ p.IsBase (range x \ {f}) ∧ p.IsBase (insert f (range y)) := by
  constructor
  · rintro ⟨i,hi,rfl⟩
    rw [← range_delete hx]
    exact ⟨mem_range_self _,(p.term_ne_zero_iff x y i).mp hi⟩
  · rintro ⟨⟨i,rfl⟩,hb,hd⟩
    rw [← range_delete hx] at hb
    exact ⟨i,(p.term_ne_zero_iff x y i).mpr ⟨hb,hd⟩,rfl⟩

end Applications.Matroid.PluckerCoordinates
