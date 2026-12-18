import Applications.Matroid.FieldRepresentation

/-! # The six-label support in varying characteristic -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.SixRelations
open FieldPlucker
variable {K L : Type*} [Field K] [Field L]

def columns (b : K) : Fin 6 → Fin 3 → K :=
  ![![1,0,0],![0,1,0],![0,0,1],![1,1,1],![0,1,b],![1,b⁻¹,0]]

theorem full (b : K) : ∃ t, minor (columns b) t ≠ 0 := by
  refine ⟨![0,1,2],?_⟩
  change (Matrix.of (fun i j ↦ columns b (![0,1,2] i) j)).det ≠ 0
  simp [Matrix.det_fin_three,columns]

/-- Exactly 015 and 124 vanish among the increasing triples. -/
theorem sorted (b : K) (h0 : b ≠ 0) (h1 : b ≠ 1) (h2 : b ≠ 2)
    (i j k : Fin 6) (hij : i < j) (hjk : j < k) :
    minor (columns b) ![i,j,k] ≠ 0 ↔
      (i,j,k) ≠ (0,1,5) ∧ (i,j,k) ≠ (1,2,4) := by
  change (Matrix.of (fun x y ↦ columns b (![i,j,k] x) y)).det ≠ 0 ↔ _
  rw [Matrix.det_fin_three]
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals fin_cases k <;> try contradiction
  all_goals simp [columns,h0,h1,sub_ne_zero,inv_eq_one]
  exact fun e ↦ h2 (by linear_combination e)

def realization (b : K) : StrongCoefficientMatroid K (Fin 6) 3 :=
  .mk (maximalMinors (columns b) (full b)) (maximalMinors_strong _ _)

/-- Compare the native matroids using the increasing enumeration of each basis. -/
theorem same_support (b : K) (h0 : b ≠ 0) (h1 : b ≠ 1) (h2 : b ≠ 2)
    (c : L) (g0 : c ≠ 0) (g1 : c ≠ 1) (g2 : c ≠ 2) :
    (realization b).native = (realization c).native := by
  apply _root_.Matroid.ext_isBase (by rw [StrongCoefficientMatroid.native_ground,
    StrongCoefficientMatroid.native_ground])
  classical
  intro B _
  simp only [realization,StrongCoefficientMatroid.native_mk,PluckerCoordinates.native_isBase]
  by_cases hn : B.ncard = 3
  · have hc : B.toFinset.card = 3 := by rw [← Set.ncard_eq_toFinset_card',hn]
    let t := B.toFinset.orderEmbOfFin hc
    have hr : Set.range ![t 0,t 1,t 2] = B := by
      rw [show ![t 0,t 1,t 2] = ⇑t by funext i; fin_cases i <;> rfl]
      exact (B.toFinset.range_orderEmbOfFin hc).trans (Set.coe_toFinset _)
    have hij := t.strictMono (show 0 < (1 : Fin 3) by decide)
    have hjk := t.strictMono (show 1 < (2 : Fin 3) by decide)
    rw [← hr]
    rw [PluckerCoordinates.isBase_range,PluckerCoordinates.isBase_range,
      maximalMinors_apply,maximalMinors_apply,sorted b h0 h1 h2 _ _ _ hij hjk,
      sorted c g0 g1 g2 _ _ _ hij hjk]
  exact ⟨fun h ↦ (hn h.ncard).elim,fun h ↦ (hn h.ncard).elim⟩

end Applications.Matroid.SixRelations
