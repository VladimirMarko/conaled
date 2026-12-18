import Applications.Matroid.RobustRank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.HahnSeries.Summable

/-! # Rank bounds for lifts with prescribed leading exponents

Develin, Santos and Sturmfels, Theorem 3.3(c) and Proposition 3.6.
Use the Hahn field with real exponents and coefficient field K.
The lower bound below only needs a row-strict minor and works in any
characteristic. The explicit unit-coefficient lift uses characteristic zero. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FieldPlucker
open HahnSeries Matrix
open scoped Classical
variable {X Y : Type*} {K : Type*} [Field K] {n : ℕ}

def Lifts (D : X → Y → ℝ) (A : Matrix X Y (HahnSeries ℝ K)) :=
  ∀ x y, (A x y).orderTop = ↑(D x y)

namespace Lifts

private theorem strict_sum {ι : Type*} (s : Finset ι) (f : ι → HahnSeries ℝ K)
    (a : WithTop ℝ) (ha : a < ⊤) (h : ∀ i ∈ s, a < (f i).orderTop) :
    a < (∑ i ∈ s, f i).orderTop := by
  induction s using Finset.induction_on with
  | empty => simpa using ha
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (lt_min (h _ (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).trans_le min_orderTop_le_orderTop_add

/-- In a hypothetical kernel vector, take a coordinate of least order.
The corresponding row would have a unique least-order summand. -/
theorem strict_rank (A : Matrix (Fin n) (Fin n) (HahnSeries ℝ K))
    (h : ∀ i j, i ≠ j → (A i i).orderTop < (A i j).orderTop)
    (hd : ∀ i, (A i i).orderTop ≠ ⊤) : A.rank = n := by
  refine Eq.trans ?_ (Fintype.card_fin n)
  apply mulVec_surjective_iff_rank_eq_card.mp
  rw [mulVec_surjective_iff_isUnit,← mulVec_injective_iff_isUnit]
  intro x y he
  let z := x-y
  have hz : A.mulVec z = 0 := by unfold z; rw [mulVec_sub,he,sub_self]
  by_contra hn
  obtain ⟨j,hj⟩ : ∃ j, z j ≠ 0 := by
    by_contra! h0
    exact hn (sub_eq_zero.mp (funext h0))
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_min_image (fun k => (z k).orderTop)
    ⟨j,Finset.mem_univ _⟩
  have hzi : (z i).orderTop ≠ ⊤ :=
    ne_top_of_le_ne_top (mt orderTop_eq_top.mp hj) (hi j (Finset.mem_univ _))
  let f := fun k => A i k * z k
  have hf : (f i).orderTop < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    apply mt orderTop_eq_top.mp
    exact mul_ne_zero (mt orderTop_eq_top.mpr (hd i)) (mt orderTop_eq_top.mpr hzi)
  have ht : (f i).orderTop < (∑ k ∈ Finset.univ.erase i, f k).orderTop := by
    refine strict_sum _ f _ hf fun k hk => ?_
    dsimp [f]
    rw [orderTop_mul,orderTop_mul]
    exact WithTop.add_lt_add_of_lt_of_le hzi (h _ _ (Finset.mem_erase.mp hk).1.symm)
      (hi k (Finset.mem_univ _))
  have ha := orderTop_add_eq_left ht
  rw [Finset.add_sum_erase _ _ (Finset.mem_univ i),
    show ∑ k, f k = 0 from congrFun hz i,orderTop_zero] at ha
  exact hf.ne ha.symm

variable [Fintype Y] {D : X → Y → ℝ}

theorem lower {A : Matrix X Y (HahnSeries ℝ K)} (ha : Lifts D A)
    (x : Fin n → X) (y : Fin n → Y) (h : ∀ i j, i ≠ j → D (x i) (y i) < D (x i) (y j)) :
    n ≤ A.rank := by
  refine (strict_rank (A.submatrix x y) ?_ ?_).symm.trans_le (A.rank_submatrix_le x y)
  · intro i j hij
    simp only [submatrix_apply,ha _ _,WithTop.coe_lt_coe]
    exact h _ _ hij
  intro i
  simp [ha _ _]

end Lifts

variable (K : Type*) [Field K]

def monomial : WithTop ℝ → HahnSeries ℝ K
  | ⊤ => 0
  | (a : ℝ) => HahnSeries.single a 1

theorem monomial_mul (a b : WithTop ℝ) :
    monomial K a * monomial K b = monomial K (a+b) := by
  cases a <;> cases b <;> simp [monomial,single_mul_single,← WithTop.coe_add]

theorem coeff_monomial (a : WithTop ℝ) (b : ℝ) :
    (monomial K a).coeff b = if ↑b = a then 1 else 0 := by
  cases a <;> simp [monomial,coeff_single]

theorem least_order [CharZero K] (f : Fin n → WithTop ℝ) {a : ℝ}
    (h : IsLeast (Set.range f) ↑a) :
    (∑ i, monomial K (f i)).orderTop = ↑a := by
  obtain ⟨⟨j,hj⟩,hl⟩ := h
  apply le_antisymm
  · apply orderTop_le_of_coeff_ne_zero
    simp only [coeff_sum,coeff_monomial,Finset.sum_boole,Nat.cast_ne_zero,Finset.card_ne_zero]
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj.symm⟩⟩
  suffices ∀ s : Finset (Fin n), ↑a ≤ (∑ i ∈ s, monomial K (f i)).orderTop from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have he : (monomial K (f i)).orderTop = f i := by
      cases f i <;> simp [monomial]
    exact (le_min ((hl ⟨i,rfl⟩).trans_eq he.symm) ih).trans min_orderTop_le_orderTop_add

theorem RealTerms.lift [CharZero K] [Fintype Y] {D : X → Y → ℝ} (ht : RealTerms D n) :
    ∃ A : Matrix X Y (HahnSeries ℝ K), Lifts D A ∧ A.rank ≤ n := by
  obtain ⟨L,R,h⟩ := ht
  let A := Matrix.of fun x j => monomial K (L j x)
  let B := Matrix.of fun j y => monomial K (R j y)
  refine ⟨A * B,?_,(rank_mul_le_left _ _).trans
    ((rank_le_card_width _).trans_eq (Fintype.card_fin _))⟩
  intro x y
  simp only [mul_apply,A,B,of_apply,monomial_mul]
  exact least_order K _ (h x y)

end Applications.Matroid.FieldPlucker
