import Applications.Matroid.ContinuationBlocks
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Tropical minors and min-plus factorizations

We order the columns of a minor by its unique minimizing permutation.
The transposition argument follows Develin, Santos and Sturmfels,
On the rank of a tropical matrix. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FieldPlucker
open scoped Classical
variable {X Y : Type*} (D : X → Y → ℝ)

/-- A square submatrix with a unique minimum-weight matching. -/
def TropicalMinor (m : ℕ) :=
  ∃ (x : Fin m ↪ X) (y : Fin m ↪ Y), ∀ σ : Equiv.Perm (Fin m), σ ≠ 1 →
    (∑ i, D (x i) (y i)) < ∑ i, D (x i) (y (σ i))

def tropicalRank := sSup {m | TropicalMinor D m}

def RealTerms (m : ℕ) :=
  ∃ (L : Fin m → X → WithTop ℝ) (R : Fin m → Y → WithTop ℝ),
    ∀ x y, IsLeast (Set.range fun j => L j x + R j y) (D x y : WithTop ℝ)

def minPlusRank := sInf {m | RealTerms D m}

variable {D} {n m : ℕ}

theorem TropicalMinor.le_terms (h : TropicalMinor D m) (ht : RealTerms D n) : m ≤ n := by
  obtain ⟨x,y,hh⟩ := h
  obtain ⟨L,R,hf⟩ := ht
  choose f he using fun i => (hf (x i) (y i)).1
  suffices Function.Injective f by simpa using Fintype.card_le_of_injective _ this
  intro a b hab
  by_contra hn
  let σ := Equiv.swap a b
  have hs : σ ≠ 1 := fun h => hn (by simpa [σ] using (DFunLike.congr_fun h a).symm)
  have same (i) : f i = f (σ i) := by
    unfold σ; rw [Equiv.swap_apply_def]
    split
    · subst i; exact hab
    split
    · subst i; exact hab.symm
    rfl
  have lt := WithTop.coe_lt_coe (α := ℝ) |>.mpr (hh σ hs)
  rw [WithTop.coe_sum,WithTop.coe_sum] at lt
  refine lt.not_ge ?_
  calc
    _ ≤ ∑ i, (L (f i) (x i) + R (f (σ i)) (y (σ i))) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← same]
      exact (hf _ _).2 ⟨f i,rfl⟩
    _ = ∑ i, (L (f i) (x i) + R (f i) (y i)) := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
        Equiv.sum_comp σ (fun i => R (f i) (y i))]
    _ = _ := Finset.sum_congr rfl fun i _ => he i

theorem ranks_of_minor (h : TropicalMinor D n) (ht : RealTerms D n) :
    tropicalRank D = n ∧ minPlusRank D = n := by
  have hm : IsGreatest {m | TropicalMinor D m} n := ⟨h,fun _ g => g.le_terms ht⟩
  have hl : IsLeast {m | RealTerms D m} n := ⟨ht,fun _ g => h.le_terms g⟩
  exact ⟨hm.csSup_eq,hl.csInf_eq⟩

theorem Blocks.minor {R : X → Y → Prop} (B : Blocks R n)
    (h : ∀ i j, i ≠ j → D (B.row i) (B.col i) < D (B.row i) (B.col j)) :
    TropicalMinor D n := by
  refine ⟨⟨B.row,B.row_injective⟩,⟨B.col,B.col_injective⟩,fun σ hs => ?_⟩
  obtain ⟨i,hi⟩ : ∃ i, i ≠ σ i := by
    by_contra! he
    exact hs (Equiv.ext fun i => (he i).symm)
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i,Finset.mem_univ _,h _ _ hi⟩
  by_cases he : j = σ j
  · rw [← he]
  exact (h _ _ he).le

end Applications.Matroid.FieldPlucker
