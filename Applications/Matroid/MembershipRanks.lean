import Applications.Matroid.ContinuationBlocks
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Basic.Real.Basic

/-! # Three ranks of a relation with disjoint continuation classes -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FieldPlucker
open scoped Classical

variable {X Y : Type*} (R : X → Y → Prop)

def membershipMatrix (F : Type*) [Zero F] [One F] : Matrix X Y F :=
  Matrix.of fun x y => if R x y then 1 else 0

/-- No disjointness or partition assumption on competing covers. -/
def Covered (m : ℕ) := ∃ (A : Fin m → Set X) (B : Fin m → Set Y),
  ∀ x y, R x y ↔ ∃ i, x ∈ A i ∧ y ∈ B i

def booleanRank := sInf {m | Covered R m}

def NonnegativeFactors (D : Matrix X Y ℝ) (m : ℕ) :=
  ∃ (A : Matrix X (Fin m) ℝ) (B : Matrix (Fin m) Y ℝ),
    (∀ x i, 0 ≤ A x i) ∧ (∀ i y, 0 ≤ B i y) ∧ A * B = D

def nonnegativeRank (D : Matrix X Y ℝ) := sInf {m | NonnegativeFactors D m}

namespace Blocks
variable {R} {n : ℕ} (D : Blocks R n)
include D

theorem booleanRank_eq : booleanRank R = n := by
  have h : Covered R n := ⟨D.left,D.right,D.covers⟩
  refine le_antisymm (Nat.sInf_le h) ?_
  obtain ⟨a,b,hc⟩ := show Covered R (booleanRank R) from
    Nat.sInf_mem (s := {m | Covered R m}) ⟨n,h⟩
  choose f hf using fun i => (hc _ _).mp ((D.diagonal i i).mpr rfl)
  have hi : Function.Injective f := by
    intro i j he
    exact (D.diagonal i j).mp ((hc _ _).mpr ⟨f i,(hf i).1,he.symm ▸ (hf j).2⟩)
  simpa using Fintype.card_le_of_injective _ hi

variable (F : Type*) [Field F]

def leftMatrix := Matrix.of fun x i => if x ∈ D.left i then (1 : F) else 0
def rightMatrix := Matrix.of fun i y => if y ∈ D.right i then (1 : F) else 0

theorem factorization : D.leftMatrix F * D.rightMatrix F = membershipMatrix R F := by
  ext x y
  rw [Matrix.mul_apply]
  by_cases h : R x y
  · obtain ⟨i,hx,hy⟩ := (D.covers x y).mp h
    rw [Finset.sum_eq_single i]
    · simp [leftMatrix,rightMatrix,membershipMatrix,h,hx,hy]
    · intro j _ hj
      have hn : x ∉ D.left j := fun h' => hj (D.row_unique h' hx)
      simp [leftMatrix,hn]
    simp
  simp only [membershipMatrix,Matrix.of_apply,ite_eq_right h]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hx : x ∈ D.left i
  · have hy : y ∉ D.right i := fun hy => h ((D.covers _ _).mpr ⟨i,hx,hy⟩)
    simp [rightMatrix,hy]
  simp [leftMatrix,hx]

variable [Fintype Y]

theorem rank_eq : (membershipMatrix R F).rank = n := by
  have h : (membershipMatrix R F).submatrix D.row D.col = 1 := by
    ext i j
    simp [membershipMatrix,D.diagonal,Matrix.one_apply]
  have hl := Matrix.rank_submatrix_le (membershipMatrix R F) D.row D.col
  rw [h,Matrix.rank_one,Fintype.card_fin] at hl
  refine le_antisymm ?_ hl
  rw [← D.factorization F]
  exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans_eq
    (Fintype.card_fin _))

theorem nonnegativeRank_eq : nonnegativeRank (membershipMatrix R ℝ) = n := by
  let M := membershipMatrix R ℝ
  have h : NonnegativeFactors M n := by
    refine ⟨D.leftMatrix ℝ,D.rightMatrix ℝ,?_,?_,D.factorization ℝ⟩
    · intro x i; simp [leftMatrix]; split <;> simp
    intro i y; simp [rightMatrix]; split <;> simp
  refine le_antisymm (Nat.sInf_le h) ?_
  obtain ⟨A,B,_,_,he⟩ := show NonnegativeFactors M (nonnegativeRank M) from
    Nat.sInf_mem (s := {m | NonnegativeFactors M m}) ⟨n,h⟩
  have ha := (Matrix.rank_mul_le_left A B).trans
    ((Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin _))
  rw [he] at ha
  exact (D.rank_eq ℝ).symm.trans_le ha

end Blocks

variable {E k : Type*} [Field k] (C : Submodule k (E → k)) (S : Set E)

/-- Flatten the tensor indexed by symbols at all coordinates by grouping
the coordinates in S as rows and those outside S as columns. -/
def flatten {F : Type*} (T : (E → k) → F) : Matrix (S → k) (↥(Sᶜ) → k) F :=
  Matrix.of fun x y => T (extendWord S x + extendWord Sᶜ y)

def codeTensor (F : Type*) [Zero F] [One F] (w : E → k) : F := if w ∈ C then 1 else 0

theorem flatten_rank [Fintype E] [Fintype k] (F : Type*) [Field F] :
    (flatten S (codeTensor C F)).rank = Nat.card (CodeState C S) := by
  have he : flatten S (codeTensor C F) = membershipMatrix (compatible C S) F := by
    ext x y
    simp [flatten,codeTensor,membershipMatrix,compatible,continuations]
    split <;> rename_i h <;> simp [h]
  rw [he]
  exact (continuationBlocks C S).rank_eq F

end Applications.Matroid.FieldPlucker
