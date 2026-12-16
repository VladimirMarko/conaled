import Applications.Matroid.BoundedComponents
import Applications.Matroid.WeakFieldChart

/-! # Over a field the component gap controls all higher relations -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.FieldPlucker
variable {k E : Type*} [Field k] {r m : ℕ} (p : PluckerCoordinates k E r)

/-- Over a field, each component is strong as soon as the three-term
relations hold. All further obstructions come from distinct components. -/
theorem bounded_iff_threeTerm_gap (hm : 3 ≤ m) :
    p.Bounded m ↔ p.ThreeTerm ∧ p.ComponentGap m := by
  refine ⟨fun hp ↦ ⟨hp.threeTerm hm,hp.componentGap⟩,?_⟩
  rintro ⟨hp,hg⟩
  exact (p.bounded_iff_components (by omega)).mpr ⟨hg,fun _ hb ↦
    ((weak_iff_strong _).mp (hp.component_weak hb)).bounded m⟩

theorem bounded_three_iff : p.Bounded 3 ↔ p.ThreeTerm := by
  rw [bounded_iff_threeTerm_gap p le_rfl]
  exact ⟨And.left,fun hp ↦ ⟨hp,hp.componentGap⟩⟩

end Applications.Matroid.FieldPlucker
