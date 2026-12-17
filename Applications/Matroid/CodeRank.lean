import Applications.Matroid.CodeDuality
import Applications.Matroid.ComplementAnnihilator

/-! # The rank of a projection, including redundant generator rows -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FieldPlucker
open Set Module
open scoped _root_.Matroid
variable {k E : Type*} [Field k] {r : ℕ} (v : E → Fin r → k) (S : Set E)

theorem puncture_rowSpace :
    puncture (rowSpace v) S = rowSpace (v ∘ (Subtype.val : S → E)) := by
  rw [puncture_eq,rowSpace,Submodule.map_span,← range_comp]
  rfl

theorem finrank_rowSpace_eq [Finite E] :
    finrank k (rowSpace v) = finrank k (Submodule.span k (range v)) := by
  let A : Matrix E (Fin r) k := Matrix.of v
  exact (Matrix.rank_eq_finrank_span_cols A).symm.trans (Matrix.rank_eq_finrank_span_row A)

theorem finrank_puncture_rowSpace [Finite S] :
    finrank k (puncture (rowSpace v) S) = finrank k (Submodule.span k (v '' S)) := by
  rw [puncture_rowSpace,finrank_rowSpace_eq,range_comp,Subtype.range_val]

variable [Fintype E] (C : Submodule k (E → k))

theorem coordinateMatroid_ofSubspace (W : RankSubspace k E r) :
    coordinateMatroid W.val = (ofSubspace W).native := by
  obtain ⟨W,rfl⟩ := W
  rfl

theorem coordinateMatroid_toSubspace (P : StrongCoefficientMatroid k E r) :
    coordinateMatroid (toSubspace P).val = P.native := by
  rw [coordinateMatroid_ofSubspace,ofSubspace_toSubspace]

theorem coordinateMatroid_codeDual :
    coordinateMatroid (codeDual C) = (coordinateMatroid C)✶ := by
  let W : RankSubspace k E (finrank k C) := ⟨C,rfl⟩
  change coordinateMatroid W.dual.val = (ofSubspace W).native✶
  rw [coordinateMatroid_ofSubspace,← StrongCoefficientMatroid.native_dual,tractDual_eq_dual,
    dual,toSubspace_ofSubspace]

theorem coordinateMatroid_eRk :
    (coordinateMatroid C).eRk S = finrank k (puncture C S) := by
  let b := finBasis k C
  let a := fun e i ↦ (b i).val e
  have ha := subspace_basis_minor C b
  have hm : coordinateMatroid C = columnMatroid a ha := by
    unfold coordinateMatroid
    rw [ofSubspace_eq_basis (⟨C,rfl⟩ : RankSubspace k E (finrank k C)) b]
    rfl
  rw [hm,column_rank]
  exact congrArg (Nat.cast : ℕ → ℕ∞) (by
    rw [← finrank_puncture_rowSpace,show rowSpace a = C from rowSpace_subspaceBasis C b])

theorem finrank_puncture :
    finrank k (puncture C S) = ((coordinateMatroid C).eRk S).toNat := by
  rw [coordinateMatroid_eRk,ENat.toNat_natCast]

theorem finrank_puncture_add_shortened :
    finrank k (puncture C Sᶜ) + finrank k (shortened C S) = finrank k C := by
  have h : LinearMap.ker (LinearMap.funLeft k k (Subtype.val : ↥(Sᶜ) → E)) =
      LinearMap.ker (eraseCoordinates k S) := by
    ext x
    rw [mem_ker_eraseCoordinates,LinearMap.mem_ker]
    constructor
    · intro hx i hi
      by_contra hn
      exact hi (congrFun hx ⟨i,hn⟩)
    intro hx
    exact funext fun i ↦ Function.notMem_support.mp (mt (@hx i) i.property)
  rw [puncture_eq,← (shortenEquiv C S).finrank_eq,ColumnReduction.shorten_eq,← h]
  exact finrank_map_add_inf_ker _ _

theorem finrank_shortened :
    finrank k (shortened C S) = finrank k C - ((coordinateMatroid C).eRk Sᶜ).toNat := by
  rw [← finrank_puncture,← finrank_puncture_add_shortened S C,Nat.add_sub_cancel_left]

end Applications.Matroid.FieldPlucker
