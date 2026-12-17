import Applications.Matroid.CodeRank
import Applications.Matroid.Erasure

/-! # Erasure ambiguity is the rank defect of the erased check columns -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.ColumnReduction
open FieldPlucker Module Set
variable {k E : Type*} [Field k] [Fintype E] {r n : ℕ} (v : E → Fin r → k)

/-- No independence hypothesis on the check rows. -/
theorem finrank_shorten_dependency (S : Set E) :
    finrank k (shorten (dependencySpace v) S) =
      S.ncard - finrank k (Submodule.span k (v '' S)) := by
  let _ := Fintype.ofFinite S
  rw [(shortenEquiv _ _).finrank_eq,← rowSpace_orthogonal,
    ← codeDual_puncture,finrank_codeDual,finrank_puncture_rowSpace,
    ← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]

theorem finrank_shorten_eq_nullity (S : Set E) :
    finrank k (shorten (dependencySpace v) S) =
      S.ncard - ((coordinateMatroid (rowSpace v)).eRk S).toNat := by
  rw [finrank_shorten_dependency,← finrank_puncture,finrank_puncture_rowSpace]

variable [DecidableEq k] [DecidableEq E] (p : E ≃ Fin n) (xs : List E)

/-- Read the stored dual matrix only at the erased labels. -/
theorem computedDual_shortened :
    rowSpace (readDual p (computedDual p v xs) ∘ (Subtype.val : labels xs → E)) =
      shortened (dependencySpace v) (labels xs) := by
  rw [← puncture_rowSpace,computedDual_shorten,shortened]

namespace Erasure

theorem freeLabels_eq_defect :
    (freeLabels p v xs).length =
      (labels xs).ncard - finrank k (Submodule.span k (v '' labels xs)) :=
  (dimension xs p v).symm.trans (finrank_shorten_dependency v _)

omit [DecidableEq k] [DecidableEq E] in
theorem card_completions_defect (y : E → k) {x : E → k}
    (hx : x ∈ completions (dependencySpace v) xs y) :
    Nat.card (completions (dependencySpace v) xs y) =
      Nat.card k ^ ((labels xs).ncard - finrank k (Submodule.span k (v '' labels xs))) := by
  rw [← Nat.card_congr (translate _ _ _ hx),natCard_eq_pow_finrank (K := k),
    finrank_shorten_dependency]

end Erasure
end Applications.Matroid.ColumnReduction
