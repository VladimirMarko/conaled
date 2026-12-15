import Applications.Parallel.HigherChain
import Applications.AD.Jets
import Mathlib.Algebra.Polynomial.Roots

/-! Ordered holes under composition count the terms of the monomial chain rule. -/
namespace Examples.ShapeComposition
open Applications.Parallel Applications.AD.Jets Polynomial
open Applications.Parallel.HigherChain
noncomputable section

/-- Agreement at finite alphabet sizes determines the real polynomial. -/
theorem polynomial_chain (s t : Shape) (n : ℕ) :
    derivative^[n] ((X : Poly) ^ (s.size * t.size)) =
      ∑ c : OrderedFinpartition n,
        (derivative^[c.length] (X ^ s.size)).comp (X ^ t.size) *
          ∏ b : Fin c.length, derivative^[c.partSize b] (X ^ t.size) := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono ?_
  rintro _ ⟨m,rfl⟩
  simp only [Set.mem_ofPred_eq, eval_finsetSum, eval_mul, eval_comp, eval_pow, eval_X, eval_prod]
  simpa only [Nat.card_fin] using monomial (Fin m) s t n (R := ℝ)

theorem jet_chain (s t : Shape) (n : ℕ) (x : ℝ) :
    jet ((X ^ s.size : Poly).comp (X ^ t.size)) n x =
      ∑ c : OrderedFinpartition n, jet (X ^ s.size) c.length (x ^ t.size) *
        ∏ b : Fin c.length, jet (X ^ t.size) (c.partSize b) x := by
  rw [pow_comp, X_comp, ← pow_mul, mul_comm t.size]
  have e := congrArg (eval x) (polynomial_chain s t n)
  simp only [eval_finsetSum, eval_mul, eval_comp, eval_pow, eval_X, eval_prod] at e
  exact e

open Applications.Containers.Blocks OrderedFinpartition Holes

private abbrev pair := Shape.prod .leaf .leaf
private abbrev interleaved := (atomic 2).extendMiddle (1 : Fin 2)

private theorem last_visit_order :
    (classify (Fin 2) 3).symm ![1,0,1] =
      ⟨interleaved,Function.Embedding.refl (Fin 2)⟩ := by
  apply (classify _ _).symm_apply_eq.mpr
  funext i
  change _ = interleaved.index i
  fin_cases i
  · exact (index_extendMiddle_zero (atomic 2) (1 : Fin 2)).symm
  · exact (index_emb interleaved (0 : Fin 2) ⟨0,by decide⟩).symm
  · exact (index_emb interleaved (1 : Fin 2) ⟨1,by decide⟩).symm

private def contribution (c : OrderedFinpartition 2) :=
  Nat.card (Context (pair.Data Unit) pair c.length) *
    ∏ b : Fin c.length, Nat.card (Context Unit pair (c.partSize b))

private theorem same_block : contribution ((atomic 1).extendMiddle (0 : Fin 1)) = 4 := by
  unfold contribution
  change _ * (∏ b : Fin 1, _) = _
  rw [Fin.prod_univ_one, Holes.count, Holes.count]
  simp [Shape.Data, Shape.size]
  rfl

private theorem different_blocks : contribution (atomic 2) = 8 := by
  unfold contribution
  change _ * (∏ b : Fin 2, _) = _
  rw [Fin.prod_univ_two, Holes.count, Holes.count, Holes.count]
  simp [Shape.Data, Shape.size]

private theorem split_total :
    Nat.card (Context Unit (pair.subst pair) 2) =
      contribution ((atomic 1).extendMiddle (0 : Fin 1)) + contribution (atomic 2) := by
  rw [same_block,different_blocks,Holes.count]
  simp [Shape.size_subst,Shape.size]

private theorem zero_order :
    Nat.card (Context Empty (pair.subst .empty) 0) = 1 := by
  rw [Holes.count,Shape.size_subst]
  simp [Shape.size]

private theorem excess :
    Nat.card (Context Unit (pair.subst pair) 5) = 0 := by
  rw [Holes.count,Shape.size_subst]
  simp [Shape.size]

private def visits : Parts Nat pair pair 3 :=
  ⟨interleaved,⟨.inl (),.inr (),PUnit.unit,PUnit.unit⟩,by
    refine Fin.cases (motive := fun b : Fin 2 => Context Nat pair (interleaved.partSize b)) ?_ ?_
    · exact ⟨.inr (),7,PUnit.unit⟩
    · refine Fin.cases ?_ (fun j => Fin.elim0 j)
      exact ⟨.inl (),.inr (),PUnit.unit,PUnit.unit⟩⟩

private theorem interleaved_filling :
    Holes.fill _ 3 (HigherChain.chain Nat pair pair 3 visits) ![1,2,3] =
      ((7,2),(1,3)) := by
  rw [fill_chain]
  rfl

private theorem one_order :
    Nat.card (Context Unit (pair.subst pair) 1) = 4 := by
  rw [Holes.count,Shape.size_subst]
  simp [Shape.size]

end
end Examples.ShapeComposition
