import Applications.Matroid.MaskedDistance

/-! # Rank loss under projection and the remaining radical -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.FieldPlucker
open Set Module
variable {k E : Type*}

/-- Zero the coordinates in S, keeping the same ambient type. -/
noncomputable def eraseCoordinates (k : Type*) [Semiring k] (S : Set E) : (E → k) →ₗ[k] (E → k) where
  toFun := Sᶜ.indicator
  map_add' x y := by rw [Pi.add_def,indicator_add]; rfl
  map_smul' c x := by
    ext i
    by_cases hi : i ∈ S <;> simp [hi]

section
variable [Semiring k] (S : Set E)
local notation "P" => eraseCoordinates k S

theorem mem_ker_eraseCoordinates {x : E → k} :
    x ∈ LinearMap.ker P ↔ Function.support x ⊆ S := by
  rw [LinearMap.mem_ker]
  change Sᶜ.indicator x = 0 ↔ _
  simp only [funext_iff,Pi.zero_apply,subset_def,Function.mem_support]
  exact ⟨fun h i hi ↦ by by_contra hn; exact hi (by simpa [hn] using h i),
    fun h i ↦ by
      by_cases hi : i ∈ S
      · simp [hi]
      simp [hi,not_imp_comm.mp (h i) hi]⟩

theorem dotProduct_erase [Fintype E] (x y : E → k) : dotProduct (P x) (P y) = dotProduct x (P y) := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ S <;> simp [eraseCoordinates,hi]

end

variable [Field k] (W : Submodule k (E → k)) (S : Set E)
local notation "P" => eraseCoordinates k S

/-- Rank-nullity for a linear map restricted to a finite-dimensional subspace. -/
theorem finrank_map_add_inf_ker {U V : Type*} [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] (W : Submodule k U) [FiniteDimensional k W]
    (L : U →ₗ[k] V) :
    finrank k (W.map L) + finrank k ↥(W ⊓ LinearMap.ker L) = finrank k W := by
  have h := LinearMap.finrank_range_add_finrank_ker (L.comp W.subtype)
  have he : (LinearMap.ker (L.comp W.subtype)).map W.subtype = W ⊓ LinearMap.ker L := by
    ext x
    exact ⟨by rintro ⟨y,hy,rfl⟩; exact ⟨y.property,hy⟩,fun hx ↦ ⟨⟨x,hx.1⟩,hx.2,rfl⟩⟩
  rw [LinearMap.range_comp,Submodule.range_subtype,
    ((LinearMap.ker (L.comp W.subtype)).equivMapOfInjective W.subtype W.subtype_injective).finrank_eq,
    he] at h
  exact h

variable [Fintype E]

/-- The projected radical is the ordinary radical on the image. -/
theorem map_maskedRadical :
    (maskedRadical W S).map P = maskedRadical (W.map P) ∅ := by
  rw [maskedRadical_empty]
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨⟨x,hx.1,rfl⟩,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact (dotProduct_erase S z x).trans (hx.2 z hz)
  rintro ⟨⟨x,hx,rfl⟩,ho⟩
  refine ⟨x,⟨hx,fun z hz ↦ ?_⟩,rfl⟩
  exact (dotProduct_erase S z x).symm.trans (ho _ ⟨z,hz,rfl⟩)

theorem maskedRadical_inf_ker :
    maskedRadical W S ⊓ LinearMap.ker P = W ⊓ LinearMap.ker P := by
  ext x
  refine ⟨fun hx ↦ ⟨hx.1.1,hx.2⟩,fun hx ↦ ⟨⟨hx.1,?_⟩,hx.2⟩⟩
  change P x ∈ _
  rw [LinearMap.mem_ker.mp hx.2]
  exact Submodule.zero_mem _

theorem finrank_maskedRadical_eq :
    finrank k (maskedRadical W S) = finrank k W - finrank k (W.map P) +
      finrank k (maskedRadical (W.map P) ∅) := by
  have h := finrank_map_add_inf_ker (maskedRadical W S) P
  rw [map_maskedRadical,maskedRadical_inf_ker] at h
  have := finrank_map_add_inf_ker W P
  omega

end Applications.Matroid.FieldPlucker
