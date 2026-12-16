import Applications.Matroid.CauchyBinet
import Applications.Matroid.BinaryKernel

/-! # Gram determinants, row spaces and basis parity -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid
open Matrix Function
namespace FieldPlucker
variable {k E : Type*} [Field k] [Fintype E] {r : ℕ}
  (v : E → Fin r → k) (hv : ∃ x, minor v x ≠ 0)

/-- Gram matrix of the coordinate rows, using the bilinear dot product. -/
def rowGram : Matrix (Fin r) (Fin r) k :=
  (Matrix.of v)ᵀ * Matrix.of v

include hv in
theorem det_rowGram_ne_zero_iff :
    (rowGram v).det ≠ 0 ↔ Disjoint (rowSpace v) (dependencySpace v) := by
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit,Matrix.mulVec_injective_iff]
  change LinearIndependent k (columnMap v ∘ (fun i e ↦ v e i)) ↔ _
  exact ⟨fun h ↦ Submodule.range_ker_disjoint h,fun h ↦ (row_independent v hv).map h⟩

omit [Fintype E] in
private theorem det_gram_minor (f : Fin r → E) :
    ((Matrix.of v)ᵀ.submatrix id f).det = minor v f := by
  rw [← det_transpose]
  rfl

/-- Choose one tuple for each basis. A change of ordering has no
effect on the squared minor. -/
theorem det_rowGram [Fintype {B // (columnMatroid v hv).IsBase B}]
    (t : {B // (columnMatroid v hv).IsBase B} → Fin r → E)
    (ht : ∀ B, Set.range (t B) = B.val) :
    (rowGram v).det = ∑ B, minor v (t B) ^ 2 := by
  have hi (B) : Injective (t B) := by
    have hb := (PluckerCoordinates.native_isBase _ _ _).mp B.property
    rw [← Set.injOn_univ,← Set.ncard_image_iff (Set.finite_univ)]
    rw [Set.image_univ,ht,hb.ncard,Set.ncard_univ,Nat.card_fin]
  unfold rowGram
  rw [cauchy_binet _ _ t hi]
  · apply Finset.sum_congr rfl
    intro B _
    rw [det_gram_minor,pow_two]
    rfl
  · intro B C he
    exact Subtype.ext ((ht B).symm.trans (he.trans (ht C)))
  intro f hf
  rw [det_gram_minor] at hf
  have hb : (columnMatroid v hv).IsBase (Set.range f) := ⟨f,rfl,hf⟩
  exact ⟨⟨_,hb⟩,(ht ⟨_,hb⟩).symm⟩

end FieldPlucker

namespace Binary
open FieldPlucker
variable {E : Type*} [Fintype E] {r : ℕ} (v : E → Fin r → ZMod 2) (hv : ∃ x, minor v x ≠ 0)

/-- In characteristic two over the prime field, each basis contributes one. -/
theorem det_rowGram_eq_card :
    (rowGram v).det = (Nat.card {B // (columnMatroid v hv).IsBase B} : ZMod 2) := by
  classical
  let := Fintype.ofFinite {B // (columnMatroid v hv).IsBase B}
  have hb (B : {B // (columnMatroid v hv).IsBase B}) :
      ∃ f, Set.range f = B.val ∧ minor v f ≠ 0 := B.property
  choose t ht hn using hb
  have ho (B) : minor v (t B) = 1 := (eq_zero_or_one _).resolve_left (hn B)
  rw [det_rowGram v hv t ht,Nat.card_eq_fintype_card]
  simp [ho]

end Binary
end Applications.Matroid
