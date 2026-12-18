import Applications.Matroid.SyndromeSpan

/-! # Computing an independent coordinate system for a cut -/
set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.ColumnReduction
open FieldPlucker Set Module
variable {E k : Type*} [Field k] [DecidableEq k] [DecidableEq E] [Fintype E]
  {n r : ℕ} (p : E ≃ Fin n) (v : E → Fin r → k) (xs ys : List E)

local notation "ds" => freeLabels p v xs

/-- Take partial syndromes of a computed basis of the whole code.
Store the basis once before forming the projected rows. -/
def stateGenerators : Fin (ds).length → Fin r → k :=
  let w := readDual p (computedDual p v xs)
  fun j ↦ columnMap v (fun e ↦ if e ∈ ys then w e j else 0)

def stateBasis := orderedBasis (stateGenerators p v xs ys) (List.finRange (ds).length)

theorem stateBasis_indep :
    LinearIndepOn k (stateGenerators p v xs ys) (labels (stateBasis p v xs ys)) :=
  orderedBasis_indep _ _

variable (hc : ∀ e, e ∈ xs)
include hc

theorem stateGenerators_span :
    Submodule.span k (range (stateGenerators p v xs ys)) =
      (partialSyndrome (dependencySpace v) (labels ys) (columnMap v)).range := by
  let S := labels ys
  let L := (columnMap v).comp ((extendWord S).comp
    (LinearMap.funLeft k k (Subtype.val : S → E)))
  have he : (partialSyndrome (dependencySpace v) S (columnMap v)).range =
      (dependencySpace v).map L := by
    rw [partialSyndrome,LinearMap.range_comp,LinearMap.range_comp,Submodule.range_subtype,
      puncture_eq,← Submodule.map_comp,← Submodule.map_comp]
    rfl
  rw [he,← computedDual_rowSpace p v xs hc,rowSpace,Submodule.map_span,← range_comp]
  congr 2
  funext j
  apply congrArg (columnMap v)
  funext e
  by_cases he : e ∈ ys
  · simp only [ite_eq_left he]
    exact (extendWord_val S (fun i ↦ readDual p (computedDual p v xs) i.val j) ⟨e,he⟩).symm
  simp only [ite_eq_right he]
  exact (extendWord_zero S _ he).symm

theorem stateBasis_span :
    columnSpan (stateGenerators p v xs ys) (labels (stateBasis p v xs ys)) =
      columnSpan v (labels ys) ⊓ columnSpan v (labels ys)ᶜ := by
  unfold columnSpan stateBasis
  rw [(orderedBasis_span _ _).2,show labels (List.finRange (ds).length) = univ by ext; simp,
    image_univ,stateGenerators_span p v xs ys hc,partialSyndrome_range]
  rfl

theorem stateBasis_length :
    (stateBasis p v xs ys).length =
      finrank k (CodeState (dependencySpace v) (labels ys)) := by
  let B := labels (stateBasis p v xs ys)
  let _ := Fintype.ofFinite B
  have h := finrank_span_eq_card (stateBasis_indep p v xs ys)
  change finrank k (Submodule.span k (range (stateGenerators p v xs ys ∘
    (Subtype.val : B → _)))) = _ at h
  rw [range_comp,Subtype.range_val] at h
  rw [(syndromeEquiv (dependencySpace v) (labels ys) (columnMap v) rfl).finrank_eq,
    partialSyndrome_range,← stateBasis_span p v xs ys hc]
  unfold columnSpan
  rw [h,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  have he : labels (stateBasis p v xs ys) = ↑(stateBasis p v xs ys).toFinset := by ext; simp
  rw [he,Set.ncard_coe_finset,stateBasis,List.toFinset_card_of_nodup (orderedBasis_nodup _ _)]

/-- Ordinary stored elimination recovers a unique expansion supported
on the selected rows, for each live syndrome. -/
theorem state_coordinates {z : Fin r → k}
    (hz : z ∈ columnSpan v (labels ys) ⊓ columnSpan v (labels ys)ᶜ) :
    let w := stateGenerators p v xs ys
    let a := coordinates (Equiv.refl _) w (List.finRange (ds).length) z
    columnMap w a = z ∧ Function.support a ⊆ labels (stateBasis p v xs ys) ∧
      ∀ b, columnMap w b = z → Function.support b ⊆ labels (stateBasis p v xs ys) → a = b := by
  intro w a
  have h : z ∈ columnSpan w (labels (List.finRange (ds).length)) := by
    rw [← stateBasis_span p v xs ys hc] at hz
    rwa [columnSpan,stateBasis,(orderedBasis_span _ _).2] at hz
  have he := coordinates_spec (Equiv.refl _) w _ h
  exact ⟨he.1,he.2,fun _ ↦ coordinates_unique (Equiv.refl _) w _ h⟩

end Applications.Matroid.ColumnReduction
