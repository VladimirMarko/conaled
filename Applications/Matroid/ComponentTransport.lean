import Applications.Matroid.WeakDecomposition

/-! # Change of tract coefficients commutes with decomposition and gluing -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.PluckerCoordinates
open Set Coefficients
variable {F G E : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
  [CommGroupWithZero G] [NullRelation G] [Tract G] {r : ℕ}
  (f : Coefficients.Hom F G) {p : PluckerCoordinates F E r} {B : Set E}

/-- A tract homomorphism reflects zero, so it preserves exactly the
same edges and vertices, even when it identifies nonzero values. -/
theorem component_map (hb : p.IsBase B) :
    component ((map_isBase f p B).mpr hb) = (component hb).map f := by
  have he : (p.map f).IsBase = p.IsBase := funext fun D ↦ propext (map_isBase f p D)
  apply PluckerCoordinates.ext
  intro x
  simp only [component,map_apply]
  split_ifs <;> simp_all

theorem componentSet_map (p : PluckerCoordinates F E r) :
    (p.map f).componentSet = map f '' p.componentSet := by
  ext q
  constructor
  · rintro ⟨A,ha,rfl⟩
    have hb := (map_isBase f p A).mp ha
    exact ⟨_,⟨A,hb,rfl⟩,(component_map f hb).symm⟩
  · rintro ⟨_,⟨A,ha,rfl⟩,rfl⟩
    exact ⟨A,_,component_map f ha⟩

variable {S : Set (PluckerCoordinates F E r)}

theorem IsDecomposition.image (h : IsDecomposition S) : IsDecomposition (map f '' S) := by
  have hh := (h.threeTerm.map f).isDecomposition
  rwa [componentSet_map, h.componentSet_assemble] at hh

theorem IsDecomposition.assemble_image (h : IsDecomposition S) :
    (h.image f).assemble = h.assemble.map f := by
  apply (h.image f).threeTerm.eq_of_componentSet_eq (h.threeTerm.map f)
  rw [componentSet_map, IsDecomposition.componentSet_assemble, h.componentSet_assemble]

/-- Component systems remain distinct because any common supported
basis already forces their indices to coincide before coefficient change. -/
theorem Separated.injective_map {ι : Type*} {q : ι → PluckerCoordinates F E r}
    (h : Separated q) : Function.Injective (fun i ↦ (q i).map f) := by
  intro i j he
  obtain ⟨A,ha⟩ := (q i).exists_base
  have hb : (q j).IsBase A := by
    change (q i).map f = (q j).map f at he
    rw [← map_isBase f, ← he, map_isBase]
    exact ha
  exact h ha hb (by simp)

theorem IsDecomposition.injOn_map (h : IsDecomposition S) : InjOn (map f) S :=
  fun q hq t ht he ↦ congrArg Subtype.val
    (h.separated.injective_map f (a₁ := ⟨q,hq⟩) (a₂ := ⟨t,ht⟩) he)

end Applications.Matroid.PluckerCoordinates
