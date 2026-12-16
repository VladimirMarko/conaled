import Applications.Matroid.SignedOrthogonality
import Applications.Matroid.FieldDuality

/-! # Comparing sign families over different ordered fields -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.FieldPlucker
open Set Function Module Coefficients Coefficients.SignTract
variable {E k l : Type*} [Field k] [LinearOrder k] [IsStrictOrderedRing k]
  [Field l] [LinearOrder l] [IsStrictOrderedRing l]

/-- Coordinatewise sign patterns, retaining the zero coordinates. -/
def signFamily (W : Submodule k (E → k)) : Set (E → SignType) :=
  {X | ∃ x ∈ W, ∀ i, signMap k (x i) = X i}

theorem support_signMap {X : E → SignType} {x : E → k} (hx : ∀ i, signMap k (x i) = X i) :
    support X = support x := by
  ext i
  rw [mem_support,mem_support,← hx i,ne_eq,ne_eq,Hom.map_eq_zero_iff]

theorem signed_supports (W : Submodule k (E → k)) (S : Set E) :
    (∃ X ∈ signFamily W, X ≠ 0 ∧ support X = S) ↔ ∃ x ∈ W, x ≠ 0 ∧ support x = S := by
  simp_rw [← support_nonempty_iff]
  constructor
  · rintro ⟨X,⟨x,hx,he⟩,hn,hs⟩
    rw [support_signMap he] at hn hs
    exact ⟨x,hx,hn,hs⟩
  rintro ⟨x,hx,hn,hs⟩
  have he : support (fun i ↦ signMap k (x i)) = support x := support_signMap (fun _ ↦ rfl)
  exact ⟨_,⟨x,hx,fun _ ↦ rfl⟩,he.symm ▸ hn,he.trans hs⟩

variable [Fintype E] {r s : ℕ}

theorem isSignedCircuit_iff_minimal_sign (v : E → Fin r → k) (X : E → SignType) :
    IsSignedCircuit v X ↔ X ∈ signFamily (dependencySpace v) ∧
      Minimal (fun S ↦ ∃ Y ∈ signFamily (dependencySpace v), Y ≠ 0 ∧ support Y = S) (support X) := by
  simp_rw [signed_supports]
  constructor
  · rintro ⟨x,hx,he⟩
    rw [support_signMap he]
    exact ⟨⟨x,hx.1,he⟩,hx.2⟩
  rintro ⟨⟨x,hx,he⟩,hm⟩
  rw [support_signMap he] at hm
  exact ⟨x,⟨hx,hm⟩,he⟩

/-- It suffices to transport just the minimal signs in the opposite direction. -/
theorem orthogonal_signs_subset {W : Submodule k (E → k)} {U : Submodule l (E → l)}
    (ht : ∀ x, MinimalVector W x → (fun i ↦ signMap k (x i)) ∈ signFamily U) :
    signFamily (U.orthogonalBilin (dotProductBilin l l)) ⊆
      signFamily (W.orthogonalBilin (dotProductBilin k k)) := by
  rintro X ⟨y,hy,he⟩
  apply (exists_signs_iff _ X).mpr
  have hd : (W.orthogonalBilin (dotProductBilin k k)).orthogonalBilin (dotProductBilin k k) = W :=
    RankSubspace.dual_dual_val (⟨W,rfl⟩ : RankSubspace k E (finrank k W))
  rw [hd]
  intro x hx
  obtain ⟨z,hz,hs⟩ := ht x hx
  have hn : NullFamily (fun i ↦ z i * y i) := hy z hz
  simpa only [comp_def,Hom.map_mul,he,hs,mul_comm] using (signMap l).map_family hn

theorem orthogonal_signs_eq {W : Submodule k (E → k)} {U : Submodule l (E → l)}
    (h : signFamily W = signFamily U) :
    signFamily (W.orthogonalBilin (dotProductBilin k k)) =
    signFamily (U.orthogonalBilin (dotProductBilin l l)) := by
  apply Subset.antisymm
  · exact orthogonal_signs_subset fun x hx ↦ by rw [h]; exact ⟨x,hx.1,fun _ ↦ rfl⟩
  exact orthogonal_signs_subset fun x hx ↦ by rw [← h]; exact ⟨x,hx.1,fun _ ↦ rfl⟩

theorem row_signs_eq_of_signed_circuits {v : E → Fin r → k} {u : E → Fin s → l}
    (h : IsSignedCircuit v = IsSignedCircuit u) : signFamily (rowSpace v) = signFamily (rowSpace u) := by
  ext X
  exact (row_signs_iff v X).trans (by rw [h]; exact (row_signs_iff u X).symm)

theorem isSignedCircuit_eq_iff_dependency_signs (v : E → Fin r → k) (u : E → Fin s → l) :
    IsSignedCircuit v = IsSignedCircuit u ↔
      signFamily (dependencySpace v) = signFamily (dependencySpace u) := by
  constructor
  · intro h
    rw [← rowSpace_orthogonal,← rowSpace_orthogonal]
    exact orthogonal_signs_eq (row_signs_eq_of_signed_circuits h)
  intro h
  funext X
  rw [isSignedCircuit_iff_minimal_sign,isSignedCircuit_iff_minimal_sign,h]

theorem isSignedCircuit_eq_iff_row_signs (v : E → Fin r → k) (u : E → Fin s → l) :
    IsSignedCircuit v = IsSignedCircuit u ↔ signFamily (rowSpace v) = signFamily (rowSpace u) := by
  constructor
  · exact row_signs_eq_of_signed_circuits
  intro h
  rw [isSignedCircuit_eq_iff_dependency_signs,← rowSpace_orthogonal,← rowSpace_orthogonal]
  exact orthogonal_signs_eq h

end Applications.Matroid.FieldPlucker
