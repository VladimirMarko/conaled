module

public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring

/-! # A coordinate alternative over linearly ordered fields -/

public section

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.FieldPlucker
open Set Function
variable {k E : Type*} [Field k] [LinearOrder k] [IsStrictOrderedRing k] [Fintype E]
  {W : Submodule k (E → k)} {e i : E} {S : Set E} {x y : E → k}

private theorem positive_pairing (he : 0 < x e) (hx : ∀ j ∈ S, 0 ≤ x j)
    (hy : 0 ≤ y) (hp : 0 < y e) (hs : support y ⊆ insert e S) :
    0 < dotProduct x y := by
  refine Finset.sum_pos' ?_ ⟨e,Finset.mem_univ _,mul_pos he hp⟩
  intro j _
  by_cases h : y j = 0
  · simp [h]
  apply mul_nonneg _ (hy j)
  rcases hs h with rfl | hj
  · exact he.le
  exact hx j hj

/-- Correct the separating vector on a single coordinate. Subtracting
a multiple of x puts every member of W in the restricted subspace. -/
private theorem extend_separator (hw : x ∈ W) (hi : x i < 0)
    (he : 0 < x e) (hx : ∀ j ∈ S, 0 ≤ x j)
    (ho : ∀ z ∈ W, z i = 0 → dotProduct z y = 0)
    (hy : 0 ≤ y) (hp : 0 < y e) (hs : support y ⊆ insert e S) :
    ∃ u ∈ W.orthogonalBilin (dotProductBilin k k),
      0 ≤ u ∧ 0 < u e ∧ support u ⊆ insert e (insert i S) := by
  classical
  let a := -dotProduct x y / x i
  have ha : 0 < a :=
    div_pos_of_neg_of_neg (neg_neg_of_pos (positive_pairing he hx hy hp hs)) hi
  have hsingle : 0 ≤ (Pi.single i a : E → k) := by
    intro j
    simp only [Pi.zero_apply,Pi.single_apply]
    split <;> simp [ha.le]
  refine ⟨y + Pi.single i a,?_,fun j ↦ add_nonneg (hy j) (hsingle j),
    add_pos_of_pos_of_nonneg hp (hsingle e),?_⟩
  · intro z hz
    change dotProduct z (y + Pi.single i a) = 0
    have h := ho (z - (z i / x i) • x) (W.sub_mem hz (W.smul_mem _ hw))
      (by simp [div_mul_cancel₀ _ hi.ne])
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,sub_eq_zero] at h
    rw [dotProduct_add,dotProduct_single,h]
    unfold a
    ring
  intro j hj
  by_cases h : j = i
  · exact Or.inr (Or.inl h)
  have hn : j ∈ support y := by simpa [mem_support,Pi.single_apply,h] using hj
  exact insert_subset_insert (subset_insert i S) (hs hn)

/-- Either the subspace has a vector positive at e and nonnegative
on S, or its annihilator has a nonnegative witness positive at e and
supported inside S together with e. -/
theorem coordinate_alternative (W : Submodule k (E → k)) (e : E) (S : Set E) :
    (∃ x ∈ W, 0 < x e ∧ ∀ j ∈ S, 0 ≤ x j) ↔
      ¬ ∃ y ∈ W.orthogonalBilin (dotProductBilin k k),
        0 ≤ y ∧ 0 < y e ∧ support y ⊆ insert e S := by
  classical
  constructor
  · rintro ⟨x,hx,he,hs⟩ ⟨y,ho,hy,hp,ht⟩
    exact (positive_pairing he hs hy hp ht).ne' (ho x hx)
  induction S, toFinite S using Set.Finite.induction_on generalizing W with
  | empty =>
    intro h
    by_cases ha : ∃ x ∈ W, 0 < x e
    · simpa using ha
    push Not at ha
    apply (h ⟨Pi.single e 1,?_,?_,by simp,?_⟩).elim
    · intro z hz
      change dotProduct z (Pi.single e 1) = 0
      rw [dotProduct_single,mul_one]
      exact le_antisymm (ha z hz) (neg_nonpos.mp (ha (-z) (W.neg_mem hz)))
    · intro j
      simp [Pi.single_apply]; split <;> simp
    · intro j hj
      by_contra hn
      simp [show j ≠ e by simpa using hn] at hj
  | @insert i S _ _ ih =>
    intro h
    obtain ⟨x,hw,he,hx⟩ := ih W (by
      rintro ⟨y,ho,hy,hp,hs⟩
      exact h ⟨y,ho,hy,hp,hs.trans (insert_subset_insert (subset_insert i S))⟩)
    by_cases hi : 0 ≤ x i
    · exact ⟨x,hw,he,by simpa using And.intro hi hx⟩
    let U := W ⊓ (LinearMap.proj i : (E → k) →ₗ[k] k).ker
    obtain ⟨z,⟨hz,hzi⟩,hp,hs⟩ := ih U (by
      rintro ⟨y,ho,hy,hp,hs⟩
      exact h (extend_separator hw (lt_of_not_ge hi) he hx
        (fun z hz hzi ↦ ho z ⟨hz,hzi⟩) hy hp hs))
    have hi0 : z i = 0 := hzi
    exact ⟨z,hz,hp,by simpa using And.intro hi0.ge hs⟩

/-- Exactly one of the two orthogonal spaces has a nonnegative
member positive at the chosen label. -/
theorem positive_alternative (W : Submodule k (E → k)) (e : E) :
    (∃ x ∈ W, 0 ≤ x ∧ 0 < x e) ↔
      ¬ ∃ y ∈ W.orthogonalBilin (dotProductBilin k k), 0 ≤ y ∧ 0 < y e := by
  have h := coordinate_alternative W e univ
  simp only [mem_univ,forall_const,insert_eq_of_mem,subset_univ,and_true] at h
  exact (show (∃ x ∈ W, 0 ≤ x ∧ 0 < x e) ↔ (∃ x ∈ W, 0 < x e ∧ ∀ j, 0 ≤ x j) from
    exists_congr fun _ ↦ and_congr_right fun _ ↦ and_comm).trans h

end Applications.Matroid.FieldPlucker
