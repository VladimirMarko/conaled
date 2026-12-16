import Applications.Matroid.SignPattern
import Applications.Matroid.PositiveCircuits

/-! # Recovering sign patterns by orthogonality to signed circuits -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.FieldPlucker
open Coefficients Coefficients.SignTract Function Set
variable {E k : Type*} [Fintype E] [Field k] [LinearOrder k] [IsStrictOrderedRing k]

theorem null_signs_iff (X : E → SignType) :
    NullFamily X ↔ ((∃ i, X i = 1) ↔ ∃ j, X j = -1) := by
  simp [NullFamily,null_iff,Multiset.mem_map]

theorem null_sign_products_iff (s y : E → k) :
    NullFamily (fun i ↦ signMap k (s i) * signMap k (y i)) ↔
      (∀ i, s i * y i = 0) ∨ ((∃ i, 0 < s i * y i) ∧ ∃ j, s j * y j < 0) := by
  rw [null_signs_iff]
  simp_rw [← Hom.map_mul,signMap_apply,sign_eq_one_iff,sign_eq_neg_one_iff]
  constructor
  · intro h
    by_cases hp : ∃ i, 0 < s i * y i
    · exact Or.inr ⟨hp,h.mp hp⟩
    exact Or.inl fun i ↦ le_antisymm (le_of_not_gt fun hi ↦ hp ⟨i,hi⟩)
      (le_of_not_gt fun hi ↦ hp (h.mpr ⟨i,hi⟩))
  rintro (h | ⟨hp,hn⟩)
  · simp [h]
  exact iff_of_true hp hn

/-- A failed pattern has an oriented support-minimal obstruction. -/
theorem minimal_sign_obstruction (W : Submodule k (E → k)) (X : E → SignType)
    (hn : ¬ ∃ x ∈ W, ∀ i, signMap k (x i) = X i) :
    ∃ z, MinimalVector (W.orthogonalBilin (dotProductBilin k k)) z ∧
      (∃ i, X i * signMap k (z i) = 1) ∧ ∀ i, X i * signMap k (z i) ≠ -1 := by
  obtain ⟨y,hy,⟨i,hi⟩,ha⟩ := sign_obstruction X W hn
  have hm : i ∈ support y := by
    intro hz
    simp [show y i = 0 from hz] at hi
  obtain ⟨z,hz,hc,he⟩ := exists_conformal_at hy (toFinite _) hm
  have hs := conformal_iff_sign.mp hc
  refine ⟨z,hz,⟨i,by rwa [hs i he]⟩,fun j hj ↦ ?_⟩
  by_cases hj' : z j = 0
  · simp [hj'] at hj
  exact ha j (by rwa [← hs j hj'])

/-- Prescribed zeros are enforced. In the sign tract, orthogonality
asks for both nonzero product signs or neither. -/
theorem exists_signs_iff (W : Submodule k (E → k)) (X : E → SignType) :
    (∃ x ∈ W, ∀ i, signMap k (x i) = X i) ↔
      ∀ y, MinimalVector (W.orthogonalBilin (dotProductBilin k k)) y →
        NullFamily (fun i ↦ X i * signMap k (y i)) := by
  constructor
  · rintro ⟨x,hx,h⟩ y hy
    have ho : NullFamily (fun i ↦ x i * y i) := hy.1 x hx
    simpa only [comp_def,Hom.map_mul,h] using (signMap k).map_family ho
  intro h
  by_contra hn
  obtain ⟨z,hz,hp,ha⟩ := minimal_sign_obstruction W X hn
  obtain ⟨j,hj⟩ := ((null_signs_iff _).mp (h z hz)).mp hp
  exact ha j hj

/-- The signed circuit family alone determines the row signs.
The presentation need not have full row rank for this formulation. -/
theorem row_signs_iff {r : ℕ} (v : E → Fin r → k) (X : E → SignType) :
    (∃ x ∈ rowSpace v, ∀ i, signMap k (x i) = X i) ↔
      ∀ Y, IsSignedCircuit v Y → NullFamily (fun i ↦ X i * Y i) := by
  rw [exists_signs_iff,rowSpace_orthogonal]
  constructor
  · rintro h Y ⟨y,hy,he⟩
    simpa only [he] using h y hy
  exact fun h y hy ↦ h _ ⟨y,hy,fun _ ↦ rfl⟩

/-- For spanning columns test every dependency supported on a circuit
of the native column matroid. Only the signs of s are prescribed. -/
theorem row_signs_iff_circuits {r : ℕ} (v : E → Fin r → k) (hv : ∃ f, minor v f ≠ 0)
    (s : E → k) :
    (∃ x ∈ rowSpace v, ∀ i, signMap k (x i) = signMap k (s i)) ↔
      ∀ y ∈ dependencySpace v, (columnMatroid v hv).IsCircuit (support y) →
        (∀ i, s i * y i = 0) ∨ ((∃ i, 0 < s i * y i) ∧ ∃ j, s j * y j < 0) := by
  rw [exists_signs_iff,rowSpace_orthogonal]
  simp_rw [minimalVector_iff v hv,null_sign_products_iff,and_imp]

end Applications.Matroid.FieldPlucker
