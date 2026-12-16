import Applications.Matroid.GrassmannPlucker
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Alternating.Curry
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Field-valued Plücker coordinates

Maximal minors and normalized chart reconstruction identify strong field-valued
projective coordinates with rank-r subspaces on finite labels. Both inverse laws
and naturality for scalar extension along ring homomorphisms are proved.
-/
set_option autoImplicit false
set_option warningAsError true

namespace Applications.Matroid.FieldPlucker
open Coefficients
variable {k E : Type*} [Field k]

/-- The determinant of two labelled column vectors. -/
def minorTwo (v : E → k × k) (a b : E) : k := (v a).1 * (v b).2 - (v b).1 * (v a).2

@[simp] theorem minorTwo_self (v : E → k × k) (a : E) : minorTwo v a a = 0 := by
  simp [minorTwo]

 theorem minorTwo_swap (v : E → k × k) (a b : E) : minorTwo v b a = - minorTwo v a b := by
  simp [minorTwo, neg_sub]

/-- A nonzero two-by-two minor supplies the nonzero coordinate witness. -/
noncomputable def rankTwo (v : E → k × k) (hv : ∃ a b, minorTwo v a b ≠ 0) :
    PluckerCoordinates k E 2 where
  toFun x := minorTwo v (x 0) (x 1)
  nonzero := by
    obtain ⟨a,b,hab⟩ := hv
    exact ⟨![a,b],hab⟩
  repeated x i j hij hx := by
    fin_cases i <;> fin_cases j <;> simp_all
  swap x i j hij := by
    fin_cases i <;> fin_cases j <;>
      simp_all [minorTwo, field_epsilon, neg_sub]

end Applications.Matroid.FieldPlucker

namespace Applications.Matroid.FieldPlucker
open Coefficients
open scoped BigOperators
variable {k E : Type*} [Field k] {r : ℕ}

/-- The maximal minor on an ordered tuple of labelled vectors. -/
noncomputable def minor (v : E → Fin r → k) (x : Fin r → E) : k :=
  Matrix.det (fun i j => v (x i) j)

/-- Actual maximal minors, with a nonzero minor as the full-rank hypothesis. -/
noncomputable def maximalMinors (v : E → Fin r → k) (hv : ∃ x, minor v x ≠ 0) :
    PluckerCoordinates k E r where
  toFun := minor v
  nonzero := hv
  repeated x i j hij hx := Matrix.det_zero_of_row_eq hij (by simp [hx])
  swap x i j hij := by
    simpa only [minor, Matrix.det, field_epsilon, neg_mul, one_mul, Function.comp_def] using
      Matrix.detRowAlternating.map_swap (fun a => v (x a)) hij


@[simp] theorem maximalMinors_apply (v : E → Fin r → k) (hv : ∃ x, minor v x ≠ 0)
    (x : Fin r → E) : maximalMinors v hv x = minor v x := rfl

/-- Fixing the remaining rows makes a determinant linear in its first row. -/
noncomputable def firstMinorLinear {n : ℕ} (y : Fin n → Fin (n+1) → k) :
    (Fin (n+1) → k) →ₗ[k] k where
  toFun z := Matrix.det (Fin.cons z y)
  map_add' z w := Matrix.detRowAlternating.map_vecCons_add y z w
  map_smul' a z := Matrix.detRowAlternating.map_vecCons_smul y a z

@[simp] theorem firstMinorLinear_apply {n : ℕ} (y : Fin n → Fin (n+1) → k)
    (z : Fin (n+1) → k) : firstMinorLinear y z = Matrix.det (Fin.cons z y) := rfl

/-- A linear functional attached to each row makes an overlarge square matrix singular. -/
theorem det_cons_linear_eq_zero (v : Fin (r+1) → Fin r → k)
    (L : (Fin r → k) →ₗ[k] k) : Matrix.det (fun i => Fin.cons (L (v i)) (v i)) = 0 := by
  let A : (Fin r → k) →ₗ[k] (Fin (r+1) → k) := {
    toFun := fun z => Fin.cons (L z) z
    map_add' := by intro z w; ext i; cases i using Fin.cases <;> simp
    map_smul' := by intro a z; ext i; cases i using Fin.cases <;> simp }
  apply Matrix.det_eq_zero_of_not_linearIndependent_rows
  intro h
  have hi : LinearIndependent k v := LinearIndependent.of_comp A h
  have hc := hi.fintype_card_le_finrank
  simp only [Fintype.card_fin, Module.finrank_pi] at hc
  omega

/-- Laplace expansion proves every GP relation for maximal minors in arbitrary rank. -/
theorem maximalMinors_strong (v : E → Fin r → k) (hv : ∃ x, minor v x ≠ 0) :
    (maximalMinors v hv).Strong := by
  cases r with
  | zero => trivial
  | succ n =>
    intro x y
    let L := firstMinorLinear (v ∘ y)
    let A : Matrix (Fin (n+2)) (Fin (n+2)) k :=
      fun i => Fin.cons (L (v (x i))) (v (x i))
    have hz : A.det = 0 := det_cons_linear_eq_zero (v ∘ x) L
    have he := Matrix.det_succ_column_zero A
    rw [hz] at he
    change (∑ i, (maximalMinors v hv).relationTerms x y i) = 0
    calc
      _ = -(∑ i : Fin (n+2), (-1 : k) ^ i.val * A i 0 *
          (A.submatrix i.succAbove Fin.succ).det) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp only [PluckerCoordinates.relationTerms, field_epsilon, maximalMinors_apply,
          pow_succ, A, L, Fin.cons_zero, firstMinorLinear_apply, Matrix.submatrix,
          Fin.cons_succ, minor, Function.comp_def]
        have hc : (fun a b => v ((Fin.cons (x i) y : Fin (n+1) → E) a) b) =
            (Fin.cons (v (x i)) (v ∘ y) : Fin (n+1) → Fin (n+1) → k) := by
          funext a
          cases a using Fin.cases <;> rfl
        rw [hc]
        change (-1 : k) ^ i.val * -1 *
          Matrix.det (fun a b => v (x (i.succAbove a)) b) *
          Matrix.det (Fin.cons (v (x i)) (v ∘ y)) =
          -((-1 : k) ^ i.val * Matrix.det (Fin.cons (v (x i)) (v ∘ y)) *
            Matrix.det (fun a b => v (x (i.succAbove a)) b))
        ring
      _ = 0 := by rw [← he, neg_zero]
end Applications.Matroid.FieldPlucker

namespace Applications.Matroid.FieldPlucker
open scoped BigOperators
variable {k E : Type*} [Field k] {r : ℕ}

/-- The original two-column determinant is the corresponding maximal minor. -/
theorem minor_rankTwo (v : E → k × k) (x : Fin 2 → E) :
    minor (fun e => ![(v e).1,(v e).2]) x = minorTwo v (x 0) (x 1) := by
  change (Matrix.of (fun i j => ![(v (x i)).1,(v (x i)).2] j)).det = _
  rw [Matrix.det_fin_two]
  simp [minorTwo, mul_comm]

/-- The retained rank-two API is a specialization of the all-rank GP theorem. -/
theorem rankTwo_strong (v : E → k × k) (hv : ∃ a b, minorTwo v a b ≠ 0) :
    (rankTwo v hv).Strong := by
  have hminor : ∃ x, minor (fun e => ![(v e).1,(v e).2]) x ≠ 0 := by
    obtain ⟨a,b,h⟩ := hv
    exact ⟨![a,b],by simpa [minor_rankTwo] using h⟩
  have he : rankTwo v hv = maximalMinors (fun e => ![(v e).1,(v e).2]) hminor := by
    ext x
    exact (minor_rankTwo v x).symm
  rw [he]
  exact maximalMinors_strong _ _

/-- The rank-r field target is the row space in the labelled coordinate space. -/
def rowSpace (v : E → Fin r → k) : Submodule k (E → k) :=
  Submodule.span k (Set.range (fun i e => v e i))

/-- A nonzero maximal minor makes the r coordinate rows linearly independent. -/
theorem row_independent (v : E → Fin r → k) (hv : ∃ x, minor v x ≠ 0) :
    LinearIndependent k (fun i e => v e i) := by
  obtain ⟨x,hx⟩ := hv
  let ev : (E → k) →ₗ[k] (Fin r → k) := {
    toFun := fun w i => w (x i)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  apply LinearIndependent.of_comp ev
  exact Matrix.linearIndependent_cols_of_det_ne_zero hx

 theorem rowSpace_finrank (v : E → Fin r → k) (hv : ∃ x, minor v x ≠ 0) :
    Module.finrank k (rowSpace v) = r := by
  change Module.finrank k (Submodule.span k (Set.range (fun i e => v e i))) = r
  exact (finrank_span_eq_card (row_independent v hv)).trans (Fintype.card_fin r)

/-- Concrete rank-r subspaces, not quotient-rank-r Grassmannians. -/
def RankSubspace (k E : Type*) [Field k] [Finite E] (r : ℕ) :=
  {W : Submodule k (E → k) // Module.finrank k W = r}

noncomputable def rowSubspace [Finite E] (v : E → Fin r → k) (hv : ∃ x, minor v x ≠ 0) :
    RankSubspace k E r := ⟨rowSpace v,rowSpace_finrank v hv⟩
end Applications.Matroid.FieldPlucker

namespace Applications.Matroid.FieldPlucker
variable {k E : Type*} [Field k] [Fintype E] {r : ℕ}

/-- Independent coordinate rows have a nonzero maximal minor. -/
theorem exists_minor_of_row_independent (v : E → Fin r → k)
    (hv : LinearIndependent k (fun i e => v e i)) : ∃ x, minor v x ≠ 0 := by
  classical
  let A : Matrix (Fin r) E k := Matrix.of (fun i e => v e i)
  have hs : Submodule.span k (Set.range v) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    calc
      Module.finrank k (Submodule.span k (Set.range v)) = A.rank :=
        (Matrix.rank_eq_finrank_span_cols A).symm
      _ = r := by
        have h : LinearIndependent k A.row := hv
        simpa using h.rank_matrix
      _ = Module.finrank k (Fin r → k) := by simp
  let b := Module.Basis.ofSpan (show ⊤ ≤ Submodule.span k (Set.range v) by rw [hs])
  let e := b.indexEquiv (Pi.basisFun k (Fin r))
  let b' := b.reindex e
  have hb : ∀ i, ∃ a, v a = b' i := by
    intro i
    exact Module.Basis.ofSpan_subset
      (show ⊤ ≤ Submodule.span k (Set.range v) by rw [hs]) ⟨e.symm i,by simp [b',b]⟩
  choose x hx using hb
  refine ⟨x, ?_⟩
  have hli : LinearIndependent k (Matrix.of (fun i j => v (x i) j)).row := by
    change LinearIndependent k (fun i => v (x i))
    rw [show (fun i => v (x i)) = b' from funext hx]
    exact b'.linearIndependent
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_row_iff_isUnit.mp hli)).ne_zero

/-- Any basis of a subspace supplies full-rank labelled columns. -/
theorem subspace_basis_minor (W : Submodule k (E → k)) (b : Module.Basis (Fin r) k W) :
    ∃ x, minor (fun e i => (b i).val e) x ≠ 0 := by
  apply exists_minor_of_row_independent
  exact b.linearIndependent.map' W.subtype (by simp)

/-- Coordinates from a chosen subspace basis; independence of the basis is a separate law. -/
noncomputable def ofSubspaceBasis (W : Submodule k (E → k)) (b : Module.Basis (Fin r) k W) :
    StrongCoefficientMatroid k E r :=
  StrongCoefficientMatroid.mk (maximalMinors (fun e i => (b i).val e) (subspace_basis_minor W b))
    (maximalMinors_strong _ _)
end Applications.Matroid.FieldPlucker

namespace Applications.Matroid.FieldPlucker
variable {k E : Type*} [Field k] [Fintype E] {r : ℕ}

/-- Evaluating a subspace basis on a tuple gives an alternating determinant. -/
noncomputable def evaluationDet (W : Submodule k (E → k)) (x : Fin r → E) :
    W [⋀^Fin r]→ₗ[k] k :=
  Matrix.detRowAlternating.compLinearMap {
    toFun := fun w i => w.val (x i)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

omit [Fintype E] in
 theorem evaluationDet_basis (W : Submodule k (E → k)) (b : Module.Basis (Fin r) k W)
    (x : Fin r → E) : evaluationDet W x b = minor (fun e i => (b i).val e) x := by
  exact Matrix.det_transpose (Matrix.of (fun i j => (b j).val (x i)))

omit [Fintype E] in
/-- Changing the subspace basis multiplies every minor by the same nonzero determinant. -/
theorem basis_minor_change (W : Submodule k (E → k)) (b c : Module.Basis (Fin r) k W)
    (x : Fin r → E) :
    minor (fun e i => (c i).val e) x = b.det c * minor (fun e i => (b i).val e) x := by
  have h := congrArg (fun f : W [⋀^Fin r]→ₗ[k] k => f c)
    ((evaluationDet W x).eq_smul_basis_det b)
  simpa only [evaluationDet_basis, smul_apply, smul_eq_mul, mul_comm] using h

/-- The projective object is independent of the basis used to construct it. -/
theorem ofSubspaceBasis_eq (W : Submodule k (E → k)) (b c : Module.Basis (Fin r) k W) :
    ofSubspaceBasis W b = ofSubspaceBasis W c := by
  apply Eq.symm
  apply StrongCoefficientMatroid.mk_eq_mk.mpr
  refine ⟨Units.mk0 (b.det c) (b.isUnit_det c).ne_zero, ?_⟩
  ext x
  exact basis_minor_change W b c x

omit [Fintype E] in
/-- Recovering the row space returns the original subspace, in every rank. -/
theorem rowSpace_subspaceBasis (W : Submodule k (E → k)) (b : Module.Basis (Fin r) k W) :
    rowSpace (fun e i => (b i).val e) = W := by
  have h := congrArg (Submodule.map W.subtype) b.span_eq
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at h
  exact h
end Applications.Matroid.FieldPlucker

namespace Applications.Matroid.FieldPlucker
variable {k E : Type*} [Field k] [Fintype E] {r : ℕ}

/-- Every rank-r subspace gives a strong projective Plücker object. -/
noncomputable def ofSubspace (W : RankSubspace k E r) : StrongCoefficientMatroid k E r :=
  ofSubspaceBasis W.val (Module.finBasisOfFinrankEq k W.val W.property)

 theorem ofSubspace_eq_basis (W : RankSubspace k E r) (b : Module.Basis (Fin r) k W.val) :
    ofSubspace W = ofSubspaceBasis W.val b :=
  ofSubspaceBasis_eq _ _ _

 theorem rowSubspace_basis (W : RankSubspace k E r) (b : Module.Basis (Fin r) k W.val) :
    rowSubspace (fun e i => (b i).val e) (subspace_basis_minor W.val b) = W := by
  apply Subtype.ext
  exact rowSpace_subspaceBasis W.val b
end Applications.Matroid.FieldPlucker

namespace Applications.Matroid.FieldPlucker
open Coefficients
open scoped BigOperators
variable {k E : Type*} [Field k] {n : ℕ}

noncomputable def chart (p : PluckerCoordinates k E (n+1)) (b : Fin (n+1) → E)
    (e : E) (i : Fin (n+1)) : k :=
  (-1)^i.val * p (Fin.cons e (b ∘ i.succAbove)) / p b

theorem gp_expansion (p : PluckerCoordinates k E (n+1)) (hp : p.Strong)
    (b : Fin (n+1) → E) (e : E) (y : Fin n → E) :
    p b * p (Fin.cons e y) = ∑ j : Fin (n+1),
      (-1 : k)^j.val * p (Fin.cons e (b ∘ j.succAbove)) * p (Fin.cons (b j) y) := by
  have h := hp (Fin.cons e b) y
  change (∑ i, p.relationTerms (Fin.cons e b) y i) = 0 at h
  rw [Fin.sum_univ_succ] at h
  have hz : p.relationTerms (Fin.cons e b) y 0 = -(p b * p (Fin.cons e y)) := by
    simp [PluckerCoordinates.relationTerms, field_epsilon, Fin.cons_comp_succ]
  have hs : ∀ j : Fin (n+1), p.relationTerms (Fin.cons e b) y j.succ =
      (-1 : k)^j.val * p (Fin.cons e (b ∘ j.succAbove)) * p (Fin.cons (b j) y) := by
    intro j
    simp only [PluckerCoordinates.relationTerms, field_epsilon, Fin.val_succ,
      Fin.cons_comp_succ_succAbove, Fin.cons_succ, pow_succ]
    change (-1 : k)^j.val * -1 * -1 * p (Fin.cons e (b ∘ j.succAbove)) *
      p (Fin.cons (b j) y) = _
    ring
  simp only [hz, hs] at h
  exact neg_add_eq_zero.mp h

theorem chart_expansion (p : PluckerCoordinates k E (n+1)) (hp : p.Strong)
    (b : Fin (n+1) → E) (hb : p b ≠ 0) (e : E) (y : Fin n → E) :
    p (Fin.cons e y) = ∑ j, chart p b e j * p (Fin.cons (b j) y) := by
  apply (mul_left_cancel₀ hb)
  rw [gp_expansion p hp b, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold chart
  field_simp

theorem cons_delete_nonzero (p : PluckerCoordinates k E (n+1))
    (b : Fin (n+1) → E) (hb : p b ≠ 0) (i : Fin (n+1)) :
    p (Fin.cons (b i) (b ∘ i.succAbove)) ≠ 0 := by
  apply (p.isBase_range _).mp
  rw [Fin.range_cons, PluckerCoordinates.range_delete (p.injective_of_ne_zero hb),
    Set.insert_sdiff_singleton, Set.insert_eq_of_mem (Set.mem_range_self i)]
  exact ⟨b,rfl,hb⟩

theorem chart_basis_offdiag (p : PluckerCoordinates k E (n+1)) (b : Fin (n+1) → E)
    (i j : Fin (n+1)) (hij : i ≠ j) : chart p b (b i) j = 0 := by
  obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq hij
  have hz : p (Fin.cons (b i) (b ∘ j.succAbove)) = 0 := by
    apply p.repeated _ 0 l.succ (Fin.succ_ne_zero l).symm
    simp [hl]
  simp [chart,hz]

theorem chart_basis_diag (p : PluckerCoordinates k E (n+1)) (hp : p.Strong)
    (b : Fin (n+1) → E) (hb : p b ≠ 0) (i : Fin (n+1)) : chart p b (b i) i = 1 := by
  classical
  have h := chart_expansion p hp b hb (b i) (b ∘ i.succAbove)
  rw [Finset.sum_eq_single i] at h
  · apply mul_right_cancel₀ (cons_delete_nonzero p b hb i)
    simpa only [one_mul] using h.symm
  · intro j _ hji
    rw [chart_basis_offdiag p b i j hji.symm, zero_mul]
  · simp

 theorem chart_basis (p : PluckerCoordinates k E (n+1)) (hp : p.Strong)
    (b : Fin (n+1) → E) (hb : p b ≠ 0) (i j : Fin (n+1)) :
    chart p b (b i) j = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j; simp [chart_basis_diag p hp b hb]
  · simp [h, chart_basis_offdiag p b i j h]

 theorem minor_chart_basis (p : PluckerCoordinates k E (n+1)) (hp : p.Strong)
    (b : Fin (n+1) → E) (hb : p b ≠ 0) : minor (chart p b) b = 1 := by
  have he : Matrix.of (fun i j => chart p b (b i) j) = 1 := by
    ext i j
    simp [chart_basis p hp b hb, Matrix.one_apply]
  change (Matrix.of (fun i j => chart p b (b i) j)).det = 1
  rw [he, Matrix.det_one]

theorem tuple_perm_eq {F : Type*} [CommGroupWithZero F] [Coefficients.NullRelation F]
    [Coefficients.Tract F] (p q : PluckerCoordinates F E (n+1)) {x : Fin (n+1) → E}
    (hx : p x = q x) (σ : Equiv.Perm (Fin (n+1))) : p (x ∘ σ) = q (x ∘ σ) := by
  induction σ using Equiv.Perm.swap_induction_on' with
  | one => exact hx
  | mul_swap σ i j hij ih =>
    change p ((x ∘ σ) ∘ Equiv.swap i j) = q ((x ∘ σ) ∘ Equiv.swap i j)
    rw [p.swap _ i j hij, q.swap _ i j hij, ih]

/-- First-coordinate expansion determines every tuple from one basis tuple. -/
theorem eq_of_chart_expansions (p q : PluckerCoordinates k E (n+1))
    (b : Fin (n+1) → E) (hbase : p b = q b) (A : E → Fin (n+1) → k)
    (hp : ∀ e y, p (Fin.cons e y) = ∑ j, A e j * p (Fin.cons (b j) y))
    (hq : ∀ e y, q (Fin.cons e y) = ∑ j, A e j * q (Fin.cons (b j) y)) : p = q := by
  classical
  let c (x : Fin (n+1) → E) : ℕ := ∑ i, if x i ∈ Set.range b then 0 else 1
  have h : ∀ m, ∀ x, c x = m → p x = q x := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro x hm
      by_cases hx : ∀ i, x i ∈ Set.range b
      · by_cases hxi : Function.Injective x
        · choose f hf using hx
          have hfi : Function.Injective f := by
            intro i j hij
            apply hxi
            rw [← hf i, ← hf j, hij]
          let σ := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hfi)
          have he : b ∘ σ = x := funext hf
          rw [← he]
          exact tuple_perm_eq p q hbase σ
        · have hij : ∃ i j, i ≠ j ∧ x i = x j := by
            by_contra h
            apply hxi
            intro i j he
            by_contra hij
            exact h ⟨i,j,hij,he⟩
          obtain ⟨i,j,hij,he⟩ := hij
          rw [p.repeated x i j hij he, q.repeated x i j hij he]
      · obtain ⟨i,hi⟩ := not_forall.mp hx
        let σ := Equiv.swap (0 : Fin (n+1)) i
        let z := x ∘ σ
        have hz0 : z 0 ∉ Set.range b := by simpa [z,σ] using hi
        have hcz : c z = c x := Equiv.sum_comp σ (fun j => if x j ∈ Set.range b then 0 else 1)
        have hlt : ∀ j, c (Fin.cons (b j) (Fin.tail z)) < m := by
          intro j
          rw [← hm, ← hcz]
          dsimp only [c]
          rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ, Set.mem_range_self, ite_true, hz0, ite_false,
            Fin.tail]
          omega
        have he : p z = q z := by
          rw [← Fin.cons_self_tail z, hp, hq]
          apply Finset.sum_congr rfl
          intro j _
          rw [ih _ (hlt j) _ rfl]
        have he' := tuple_perm_eq p q he σ
        simpa [z,σ, Function.comp_def] using he'
  ext x
  exact h (c x) x rfl

noncomputable def chartCoordinates (p : PluckerCoordinates k E (n+1)) (hp : p.Strong)
    (b : Fin (n+1) → E) (hb : p b ≠ 0) : PluckerCoordinates k E (n+1) :=
  (maximalMinors (chart p b) ⟨b,by rw [minor_chart_basis p hp b hb]; exact one_ne_zero⟩).scale
    (Units.mk0 (p b) hb)

theorem chartCoordinates_expansion (p : PluckerCoordinates k E (n+1)) (hp : p.Strong)
    (b : Fin (n+1) → E) (hb : p b ≠ 0) (e : E) (y : Fin n → E) :
    chartCoordinates p hp b hb (Fin.cons e y) =
      ∑ j, chart p b e j * chartCoordinates p hp b hb (Fin.cons (b j) y) := by
  classical
  let L := firstMinorLinear (chart p b ∘ y)
  have hv : chart p b e = ∑ j, chart p b e j • chart p b (b j) := by
    ext i
    simp [Finset.sum_apply, chart_basis p hp b hb, smul_eq_mul]
  have hL := congrArg L hv
  simp only [map_sum, map_smul, smul_eq_mul] at hL
  have hm : ∀ a, minor (chart p b) (Fin.cons a y) = L (chart p b a) := by
    intro a
    apply congrArg Matrix.det
    funext i
    cases i using Fin.cases <;> rfl
  simp only [chartCoordinates, PluckerCoordinates.scale_apply, Units.val_mk0, maximalMinors_apply, hm]
  rw [hL, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Every abstract strong GP tuple equals the maximal minor of its normalized chart,
multiplied by the chosen basis coordinate. -/
theorem chartCoordinates_eq (p : PluckerCoordinates k E (n+1)) (hp : p.Strong)
    (b : Fin (n+1) → E) (hb : p b ≠ 0) : chartCoordinates p hp b hb = p := by
  apply Eq.symm
  exact eq_of_chart_expansions p _ b
    (by simp [chartCoordinates, PluckerCoordinates.scale_apply, minor_chart_basis p hp b hb])
    (chart p b) (chart_expansion p hp b hb) (chartCoordinates_expansion p hp b hb)

 theorem minor_chart (p : PluckerCoordinates k E (n+1)) (hp : p.Strong)
    (b : Fin (n+1) → E) (hb : p b ≠ 0) (x : Fin (n+1) → E) :
    minor (chart p b) x = p x / p b := by
  have h := congrArg (fun q : PluckerCoordinates k E (n+1) => q x) (chartCoordinates_eq p hp b hb)
  change p b * minor (chart p b) x = p x at h
  apply (eq_div_iff hb).mpr
  simpa only [mul_comm] using h

 theorem firstMinorLinear_minor (v : E → Fin (n+1) → k) (e : E) (y : Fin n → E) :
    firstMinorLinear (v ∘ y) (v e) = minor v (Fin.cons e y) := by
  apply congrArg Matrix.det
  funext i
  cases i using Fin.cases <;> rfl

 theorem linear_row_mem {r : ℕ} (v : E → Fin r → k) (L : (Fin r → k) →ₗ[k] k) :
    (fun e => L (v e)) ∈ rowSpace v := by
  classical
  have he : (fun e => L (v e)) = ∑ i : Fin r, L (Pi.single i 1) • (fun e => v e i) := by
    funext e
    have hv : v e = ∑ i : Fin r, v e i • Pi.single i 1 := by ext j; simp [Pi.single_apply]
    rw [hv, map_sum]
    simp [Finset.sum_apply, mul_comm]
  rw [he]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

 theorem chart_row_mem (p : PluckerCoordinates k E (n+1)) (hp : p.Strong)
    (b : Fin (n+1) → E) (hb : p b ≠ 0) (c : Fin (n+1) → E) (j : Fin (n+1)) :
    (fun e => chart p c e j) ∈ rowSpace (chart p b) := by
  let L := ((-1 : k)^j.val * p b / p c) • firstMinorLinear (chart p b ∘ (c ∘ j.succAbove))
  have he : (fun e => chart p c e j) = (fun e => L (chart p b e)) := by
    funext e
    simp only [L, LinearMap.smul_apply, smul_eq_mul, firstMinorLinear_minor,
      minor_chart p hp b hb]
    unfold chart
    field_simp
  rw [he]
  exact linear_row_mem _ L

 theorem rowSpace_chart_independent (p : PluckerCoordinates k E (n+1)) (hp : p.Strong)
    (b c : Fin (n+1) → E) (hb : p b ≠ 0) (hc : p c ≠ 0) :
    rowSpace (chart p b) = rowSpace (chart p c) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact chart_row_mem p hp c hc b j
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact chart_row_mem p hp b hb c j

 theorem rowSpace_chart_minors [Fintype E] (v : E → Fin (n+1) → k)
    (hv : ∃ x, minor v x ≠ 0) (b : Fin (n+1) → E) (hb : minor v b ≠ 0) :
    rowSpace (chart (maximalMinors v hv) b) = rowSpace v := by
  have hle : rowSpace (chart (maximalMinors v hv) b) ≤ rowSpace v := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    let L := ((-1 : k)^j.val / minor v b) • firstMinorLinear (v ∘ (b ∘ j.succAbove))
    have he : (fun e => chart (maximalMinors v hv) b e j) = (fun e => L (v e)) := by
      funext e
      simp only [chart, maximalMinors_apply, L, LinearMap.smul_apply, smul_eq_mul,
        firstMinorLinear_minor]
      ring
    change (fun e => chart (maximalMinors v hv) b e j) ∈ rowSpace v
    rw [he]
    exact linear_row_mem v L
  apply Submodule.eq_of_le_of_finrank_eq hle
  rw [rowSpace_finrank v hv]
  exact rowSpace_finrank _ ⟨b,by
    rw [minor_chart_basis _ (maximalMinors_strong v hv) b hb]
    exact one_ne_zero⟩

 theorem chart_scale (p : PluckerCoordinates k E (n+1)) (b : Fin (n+1) → E)
    (hb : p b ≠ 0) (u : kˣ) : chart (p.scale u) b = chart p b := by
  ext e j
  simp only [chart, PluckerCoordinates.scale_apply]
  field_simp

variable [Fintype E]

noncomputable def coordinateSubspace : {r : ℕ} → (p : PluckerCoordinates k E r) →
    p.Strong → RankSubspace k E r
  | 0, _, _ => ⟨⊥,by simp⟩
  | n+1, p, hp =>
    let b := Classical.choose p.nonzero
    let hb := Classical.choose_spec p.nonzero
    rowSubspace (chart p b) ⟨b,by rw [minor_chart_basis p hp b hb]; exact one_ne_zero⟩

 theorem coordinateSubspace_eq_chart (p : PluckerCoordinates k E (n+1)) (hp : p.Strong)
    (b : Fin (n+1) → E) (hb : p b ≠ 0) :
    (coordinateSubspace p hp).val = rowSpace (chart p b) :=
  rowSpace_chart_independent p hp _ b (Classical.choose_spec p.nonzero) hb

 theorem coordinateSubspace_scale (p : PluckerCoordinates k E (n+1)) (hp : p.Strong)
    (u : kˣ) : coordinateSubspace (p.scale u) (hp.scale u) = coordinateSubspace p hp := by
  obtain ⟨b,hb⟩ := p.nonzero
  apply Subtype.ext
  rw [coordinateSubspace_eq_chart _ _ b (by simpa using hb),
    coordinateSubspace_eq_chart p hp b hb, chart_scale p b hb u]

 theorem coordinateSubspace_scalarEquivalent {r : ℕ} {p q : PluckerCoordinates k E r}
    (hp : p.Strong) (hq : q.Strong) (he : p.ScalarEquivalent q) :
    coordinateSubspace p hp = coordinateSubspace q hq := by
  obtain ⟨u,rfl⟩ := he
  cases r with
  | zero => rfl
  | succ n => exact coordinateSubspace_scale q hq u

noncomputable def toSubspace {r : ℕ} : StrongCoefficientMatroid k E r → RankSubspace k E r :=
  Quotient.lift (fun p => coordinateSubspace p.val p.property)
    (fun p q h => coordinateSubspace_scalarEquivalent p.property q.property h)

@[simp] theorem toSubspace_mk {r : ℕ} (p : PluckerCoordinates k E r) (hp : p.Strong) :
    toSubspace (StrongCoefficientMatroid.mk p hp) = coordinateSubspace p hp := rfl

 theorem coordinateSubspace_minors {r : ℕ} (v : E → Fin r → k) (hv : ∃ x, minor v x ≠ 0) :
    coordinateSubspace (maximalMinors v hv) (maximalMinors_strong v hv) = rowSubspace v hv := by
  apply Subtype.ext
  cases r with
  | zero =>
    change (⊥ : Submodule k (E → k)) = rowSpace v
    simp [rowSpace, Set.range_eq_empty]
  | succ n =>
    obtain ⟨b,hb⟩ := hv
    rw [coordinateSubspace_eq_chart _ _ b hb]
    exact rowSpace_chart_minors v ⟨b,hb⟩ b hb

 theorem toSubspace_ofSubspace {r : ℕ} (W : RankSubspace k E r) :
    toSubspace (ofSubspace W) = W := by
  unfold ofSubspace ofSubspaceBasis
  rw [toSubspace_mk, coordinateSubspace_minors]
  exact rowSubspace_basis W _

 theorem ofSubspace_rowSubspace {r : ℕ} (v : E → Fin r → k) (hv : ∃ x, minor v x ≠ 0) :
    ofSubspace (rowSubspace v hv) =
      StrongCoefficientMatroid.mk (maximalMinors v hv) (maximalMinors_strong v hv) := by
  let b : Module.Basis (Fin r) k (rowSpace v) := Module.Basis.span (row_independent v hv)
  rw [ofSubspace_eq_basis _ b]
  apply StrongCoefficientMatroid.mk_eq_mk.mpr
  have he : maximalMinors (fun e i => (b i).val e) (subspace_basis_minor (rowSpace v) b) =
      maximalMinors v hv := by
    have hb : ∀ i, (b i).val = (fun e => v e i) :=
      fun i => Module.Basis.coe_span_apply (row_independent v hv) i
    have hf : (fun e i => (b i).val e) = v := by
      funext e i
      exact congrFun (hb i) e
    ext x
    change minor (fun e i => (b i).val e) x = minor v x
    rw [hf]
  change (maximalMinors (fun e i => (b i).val e) (subspace_basis_minor (rowSpace v) b)).ScalarEquivalent
    (maximalMinors v hv)
  rw [he]
  exact PluckerCoordinates.scalarEquivalent_refl _

 theorem ofSubspace_toSubspace {r : ℕ} (P : StrongCoefficientMatroid k E r) :
    ofSubspace (toSubspace P) = P := by
  induction P using Quotient.inductionOn with
  | _ p =>
    cases r with
    | zero => exact Subsingleton.elim _ _
    | succ n =>
      obtain ⟨b,hb⟩ := p.val.nonzero
      let hv : ∃ x, minor (chart p.val b) x ≠ 0 :=
        ⟨b,by rw [minor_chart_basis p.val p.property b hb]; exact one_ne_zero⟩
      have hs : coordinateSubspace p.val p.property = rowSubspace (chart p.val b) hv := by
        apply Subtype.ext
        exact coordinateSubspace_eq_chart p.val p.property b hb
      change ofSubspace (coordinateSubspace p.val p.property) = StrongCoefficientMatroid.mk p.val p.property
      rw [hs, ofSubspace_rowSubspace]
      apply StrongCoefficientMatroid.mk_eq_mk.mpr
      apply PluckerCoordinates.ScalarEquivalent.symm
      exact ⟨Units.mk0 (p.val b) hb, (chartCoordinates_eq p.val p.property b hb).symm⟩

/-- Strong field Plücker classes are exactly the rank-r subspaces of labelled coordinates. -/
noncomputable def subspaceEquiv {r : ℕ} : StrongCoefficientMatroid k E r ≃ RankSubspace k E r where
  toFun := toSubspace
  invFun := ofSubspace
  left_inv := ofSubspace_toSubspace
  right_inv := toSubspace_ofSubspace
end Applications.Matroid.FieldPlucker

namespace Applications.Matroid.FieldPlucker
open Coefficients
open scoped BigOperators
variable {k K E : Type*} [Field k] [Field K] {r : ℕ}

 theorem minor_map (f : k →+* K) (v : E → Fin r → k) (x : Fin r → E) :
    minor (fun e i => f (v e i)) x = f (minor v x) :=
  (f.map_det (Matrix.of (fun i j => v (x i) j))).symm

 theorem mapped_minor_exists (f : k →+* K) (v : E → Fin r → k)
    (hv : ∃ x, minor v x ≠ 0) : ∃ x, minor (fun e i => f (v e i)) x ≠ 0 := by
  obtain ⟨x,hx⟩ := hv
  refine ⟨x, ?_⟩
  rw [minor_map]
  exact fun h => hx (f.injective (h.trans f.map_zero.symm))

 theorem maximalMinors_map (f : k →+* K) (v : E → Fin r → k)
    (hv : ∃ x, minor v x ≠ 0) :
    (maximalMinors v hv).map (Hom.ofRingHom f) =
      maximalMinors (fun e i => f (v e i)) (mapped_minor_exists f v hv) := by
  ext x
  exact (minor_map f v x).symm

/-- Scalar extension is the target-field span of the pointwise image. -/
def scalarSpan (f : k →+* K) (W : Submodule k (E → k)) : Submodule K (E → K) :=
  Submodule.span K (Set.range (fun w : W => fun e => f (w.val e)))

 theorem scalarSpan_basis (f : k →+* K) (W : Submodule k (E → k))
    (b : Module.Basis (Fin r) k W) :
    scalarSpan f W = rowSpace (fun e i => f ((b i).val e)) := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    have he : (fun e => f (w.val e)) =
        ∑ i, f (b.repr w i) • (fun e => f ((b i).val e)) := by
      funext e
      have h := congrArg (fun z : W => f (z.val e)) (b.sum_repr w)
      simpa only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
        smul_eq_mul, map_sum, map_mul] using h.symm
    change (fun e => f (w.val e)) ∈ rowSpace (fun e i => f ((b i).val e))
    rw [he]
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨b i,rfl⟩

variable [Fintype E]

noncomputable def scalarExtend (f : k →+* K) (W : RankSubspace k E r) : RankSubspace K E r := by
  let b := Module.finBasisOfFinrankEq k W.val W.property
  refine ⟨scalarSpan f W.val, ?_⟩
  rw [scalarSpan_basis f W.val b]
  exact rowSpace_finrank _ (mapped_minor_exists f _ (subspace_basis_minor W.val b))

@[simp] theorem scalarExtend_val (f : k →+* K) (W : RankSubspace k E r) :
    (scalarExtend f W).val = scalarSpan f W.val := rfl

 theorem scalarExtend_eq_rowSubspace (f : k →+* K) (W : RankSubspace k E r)
    (b : Module.Basis (Fin r) k W.val) : scalarExtend f W =
      rowSubspace (fun e i => f ((b i).val e))
        (mapped_minor_exists f _ (subspace_basis_minor W.val b)) := by
  apply Subtype.ext
  exact scalarSpan_basis f W.val b

/-- Coefficient change corresponds to scalar extension, not the bare image of a subspace. -/
theorem toSubspace_map (f : k →+* K) (P : StrongCoefficientMatroid k E r) :
    toSubspace (StrongCoefficientMatroid.map (Hom.ofRingHom f) P) =
      scalarExtend f (toSubspace P) := by
  let W := toSubspace P
  let b := Module.finBasisOfFinrankEq k W.val W.property
  have hP : P = ofSubspaceBasis W.val b := by
    rw [← ofSubspace_eq_basis W b]
    exact (ofSubspace_toSubspace P).symm
  let v := fun e i => (b i).val e
  let hv := subspace_basis_minor W.val b
  have hmap : StrongCoefficientMatroid.map (Hom.ofRingHom f) P =
      StrongCoefficientMatroid.mk
        (maximalMinors (fun e i => f (v e i)) (mapped_minor_exists f v hv))
        (maximalMinors_strong _ _) := by
    rw [hP, ofSubspaceBasis, StrongCoefficientMatroid.map_mk]
    apply StrongCoefficientMatroid.mk_eq_mk.mpr
    change ((maximalMinors v hv).map (Hom.ofRingHom f)).ScalarEquivalent
      (maximalMinors (fun e i => f (v e i)) (mapped_minor_exists f v hv))
    rw [maximalMinors_map]
    exact PluckerCoordinates.scalarEquivalent_refl _
  change toSubspace (StrongCoefficientMatroid.map (Hom.ofRingHom f) P) = scalarExtend f W
  rw [hmap, toSubspace_mk, coordinateSubspace_minors]
  exact (scalarExtend_eq_rowSubspace f W b).symm
end Applications.Matroid.FieldPlucker

namespace Applications.Matroid.FieldPlucker
variable {k E : Type*} [Field k] [Fintype E] {r : ℕ}

/-- The subspace rank cannot exceed the number of labels. This bound must not be
lost when comparing to a quotient-rank Grassmannian via truncated subtraction. -/
theorem RankSubspace.rank_le_card (W : RankSubspace k E r) : r ≤ Fintype.card E := by
  have h := W.val.finrank_le
  rw [W.property] at h
  simpa using h
end Applications.Matroid.FieldPlucker

namespace Applications.Matroid.FieldPlucker
open Coefficients
variable {k K E : Type*} [Field k] [Field K] [Fintype E] {r : ℕ}

/-- Every null-preserving coefficient map between ordinary fields is additive,
so the field recovery equivalence is natural for every such map. -/
theorem toSubspace_map_hom (f : Hom k K) (P : StrongCoefficientMatroid k E r) :
    toSubspace (StrongCoefficientMatroid.map f P) = scalarExtend f.toRingHom (toSubspace P) := by
  simpa only [Hom.ofRingHom_toRingHom] using toSubspace_map f.toRingHom P
end Applications.Matroid.FieldPlucker
