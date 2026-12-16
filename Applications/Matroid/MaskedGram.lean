import Applications.Matroid.CoordinateRestriction
import Applications.Matroid.Gram

/-! # Counting original bases avoiding a set of labels -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid
open Matrix Function Set

/-- Count original bases surviving a deletion. This count is zero if
deleting S lowers rank. -/
noncomputable def avoidingCount {E : Type*} (M : _root_.Matroid E) (S : Set E) : ℕ :=
  Nat.card {B // M.IsBase B ∧ Disjoint B S}

namespace FieldPlucker
variable {k E : Type*} [Field k] {r : ℕ} (v : E → Fin r → k) (S : Set E)

private theorem masked_minor (f : Fin r → E) (hd : Disjoint (range f) S) :
    ((Matrix.of (Sᶜ.indicator v))ᵀ.submatrix id f).det = minor v f := by
  rw [← det_transpose]
  unfold minor
  congr 1
  ext i j
  have hn : f i ∉ S := disjoint_left.mp hd (mem_range_self i)
  simp [hn]

variable [Fintype E] (hv : ∃ x, minor v x ≠ 0)

/-- Omitting the summands in S from the dot product preserves the
original matrix size, even if no basis survives. -/
noncomputable def maskedGram : Matrix (Fin r) (Fin r) k :=
  (Matrix.of (Sᶜ.indicator v))ᵀ * Matrix.of v

include hv in
theorem det_maskedGram_ne_zero_iff :
    (maskedGram v S).det ≠ 0 ↔ NondegenerateOff (rowSpace v) S := by
  have hm (x : E → k) : x ∈ dependencySpace (Sᶜ.indicator v) ↔
      Sᶜ.indicator x ∈ dependencySpace v := by
    rw [mem_dependencySpace,mem_dependencySpace]
    have he (i : Fin r) (e : E) :
        Sᶜ.indicator v e i * x e = v e i * Sᶜ.indicator x e := by
      by_cases h : e ∈ S <;> simp [h]
    simp_rw [he]
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit,Matrix.mulVec_injective_iff]
  change LinearIndependent k (columnMap (Sᶜ.indicator v) ∘ (fun i e ↦ v e i)) ↔ _
  have h : Disjoint (rowSpace v) (dependencySpace (Sᶜ.indicator v)) ↔
      NondegenerateOff (rowSpace v) S := by
    rw [Submodule.disjoint_def,NondegenerateOff,rowSpace_orthogonal]
    simp_rw [hm]
  exact (show _ ↔ Disjoint (rowSpace v) (dependencySpace (Sᶜ.indicator v)) from
    ⟨fun hi ↦ Submodule.range_ker_disjoint hi,fun hd ↦ (row_independent v hv).map hd⟩).trans h

/-- Sum over bases of the original rank only. -/
theorem det_maskedGram [Fintype {B // (columnMatroid v hv).IsBase B ∧ Disjoint B S}]
    (t : {B // (columnMatroid v hv).IsBase B ∧ Disjoint B S} → Fin r → E)
    (ht : ∀ B, Set.range (t B) = B.val) :
    (maskedGram v S).det = ∑ B, minor v (t B) ^ 2 := by
  have hi (B) : Injective (t B) := by
    have hb := (PluckerCoordinates.native_isBase _ _ _).mp B.property.1
    rw [← Set.injOn_univ,← Set.ncard_image_iff (Set.finite_univ)]
    rw [Set.image_univ,ht,hb.ncard,Set.ncard_univ,Nat.card_fin]
  unfold maskedGram
  rw [cauchy_binet _ _ t hi]
  · apply Finset.sum_congr rfl
    intro B _
    rw [masked_minor v S _ (by rw [ht]; exact B.property.2),pow_two]
    rfl
  · intro B C he
    exact Subtype.ext ((ht B).symm.trans (he.trans (ht C)))
  intro f hf
  have hd : Disjoint (range f) S := by
    apply disjoint_left.mpr
    rintro _ ⟨i,rfl⟩ hi
    exact hf (det_eq_zero_of_column_eq_zero i (by simp [hi]))
  rw [masked_minor v S f hd] at hf
  have hb : (columnMatroid v hv).IsBase (Set.range f) := ⟨f,rfl,hf⟩
  exact ⟨⟨_,hb,hd⟩,(ht ⟨_,hb,hd⟩).symm⟩

end FieldPlucker
namespace Binary
open FieldPlucker
variable {E : Type*} [Fintype E] {r : ℕ} (v : E → Fin r → ZMod 2)
  (hv : ∃ x, minor v x ≠ 0) (S : Set E)

theorem odd_avoidingCount_iff :
    Odd (avoidingCount (columnMatroid v hv) S) ↔ NondegenerateOff (rowSpace v) S := by
  classical
  let := Fintype.ofFinite {B // (columnMatroid v hv).IsBase B ∧ Disjoint B S}
  have hb (B : {B // (columnMatroid v hv).IsBase B ∧ Disjoint B S}) :
      ∃ f, Set.range f = B.val ∧ minor v f ≠ 0 := B.property.1
  choose t ht hn using hb
  have ho (B) : minor v (t B) = 1 := (eq_zero_or_one _).resolve_left (hn B)
  rw [← det_maskedGram_ne_zero_iff v S hv,det_maskedGram v S hv t ht,avoidingCount,
    Nat.card_eq_fintype_card,← Nat.not_even_iff_odd,← ZMod.natCast_eq_zero_iff_even]
  simp [ho]

end Binary
end Applications.Matroid
