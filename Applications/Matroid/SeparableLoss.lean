import Applications.Matroid.TropicalMinor
import Mathlib.InformationTheory.Hamming

/-! # Distances to relations with independent losses on the two sides

The half-word losses may be asymmetric and need no triangle inequality.
This extends the fibre construction of Sheshadri v1, Proposition 1. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FieldPlucker
open scoped Classical

structure Loss (X : Type*) where
  fee : X → X → ℝ
  self : ∀ x, fee x x = 0
  positive : ∀ x y, x ≠ y → 0 < fee x y

namespace Loss
variable {X Y : Type*} (a : Loss X) (b : Loss Y) (R : X → Y → Prop)

theorem nonneg (x y : X) : 0 ≤ a.fee x y := by
  by_cases h : x = y
  · rw [h,a.self]
  exact (a.positive _ _ h).le

def GapAt (δ : ℝ) := ∀ x y, x ≠ y → δ ≤ a.fee x y

def hamming (ι k : Type*) [Fintype ι] [DecidableEq k] : Loss (ι → k) where
  fee x y := ↑(hammingDist x y)
  self x := by simp
  positive x y h := by exact_mod_cast Nat.pos_of_ne_zero (mt hammingDist_eq_zero.mp h)

theorem hamming_gap (ι k : Type*) [Fintype ι] [DecidableEq k] :
    (hamming ι k).GapAt 1 := by
  intro x y h
  change (1 : ℝ) ≤ ↑(hammingDist x y)
  exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (mt hammingDist_eq_zero.mp h))

def distance (x : X) (y : Y) : ℝ :=
  sInf ((fun z : X × Y => a.fee x z.1 + b.fee y z.2) '' {z | R z.1 z.2})

private theorem best {A : Type*} [Finite A] (s : Set A) (h : s.Nonempty) (f : A → ℝ) :
    IsLeast (f '' s) (sInf (f '' s)) := by
  obtain ⟨x,hx,hm⟩ := (s.toFinite.toFinset).exists_min_image f (by simpa using h)
  have hw : IsLeast (f '' s) (f x) := by
    refine ⟨⟨x,by simpa using hx,rfl⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact hm y (by simpa using hy)
  rwa [hw.csInf_eq]

variable [Finite X] [Finite Y] {R} {n : ℕ} (B : Blocks R n) [NeZero n]

theorem minimum (hr : ∃ x y, R x y) (x : X) (y : Y) :
    IsLeast ((fun z : X × Y => a.fee x z.1 + b.fee y z.2) '' {z | R z.1 z.2})
      (distance a b R x y) := by
  obtain ⟨u,v,h⟩ := hr
  exact best _ ⟨(u,v),h⟩ _

theorem zero {x : X} {y : Y} (h : R x y) : distance a b R x y = 0 := by
  have hm := minimum a b ⟨x,y,h⟩ x y
  obtain ⟨⟨u,v⟩,_,he⟩ := hm.1
  exact le_antisymm (hm.2 ⟨(x,y),h,by simp [a.self,b.self]⟩)
    (he ▸ add_nonneg (a.nonneg x u) (b.nonneg y v))

include B

omit [Finite X] [Finite Y] in
theorem blocks_nonempty : ∃ x y, R x y := ⟨_,_,(B.diagonal 0 0).mpr rfl⟩

theorem separated {x : X} {y : Y} (h : ¬ R x y) {δ : ℝ} (ha : a.GapAt δ) (hb : b.GapAt δ) :
    δ ≤ distance a b R x y := by
  obtain ⟨⟨u,v⟩,hu,he⟩ := (minimum a b (blocks_nonempty B) x y).1
  rw [← he]
  by_cases hx : x = u
  · have hy : y ≠ v := fun e => h (hx.symm ▸ e.symm ▸ hu)
    exact le_add_of_nonneg_of_le (a.nonneg x u) (hb y v hy)
  exact le_add_of_le_of_nonneg (ha x u hx) (b.nonneg y v)

theorem terms : RealTerms (distance a b R) n := by
  let L (i) (x) := sInf (a.fee x '' B.left i)
  let U (i) (y) := sInf (b.fee y '' B.right i)
  refine ⟨fun i x => ↑(L i x),fun i y => ↑(U i y),fun x y => ?_⟩
  have hm := minimum a b (blocks_nonempty B) x y
  have hl (i) := best _ (B.rows i) (a.fee x)
  have hu (i) := best _ (B.cols i) (b.fee y)
  have bound (i) : distance a b R x y ≤ L i x + U i y := by
    obtain ⟨u,hx,he⟩ := (hl i).1
    obtain ⟨v,hy,hf⟩ := (hu i).1
    exact hm.2 ⟨(u,v),(B.covers _ _).mpr ⟨i,hx,hy⟩,congrArg₂ (· + ·) he hf⟩
  constructor
  · obtain ⟨⟨u,v⟩,h,he⟩ := hm.1
    obtain ⟨i,hx,hy⟩ := (B.covers u v).mp h
    have eq := le_antisymm (bound i)
      ((add_le_add ((hl i).2 ⟨u,hx,rfl⟩) ((hu i).2 ⟨v,hy,rfl⟩)).trans_eq he)
    exact ⟨i,(WithTop.coe_add _ _).symm.trans (congrArg _ eq.symm)⟩
  rintro _ ⟨i,rfl⟩
  exact (WithTop.coe_le_coe.mpr (bound i)).trans_eq (WithTop.coe_add _ _)

theorem ranks : tropicalRank (distance a b R) = n ∧ minPlusRank (distance a b R) = n := by
  refine ranks_of_minor (B.minor ?_) (terms a b B)
  intro i j hij
  rw [zero a b ((B.diagonal i i).mpr rfl)]
  obtain ⟨⟨u,v⟩,hu,he⟩ := (minimum a b (blocks_nonempty B) (B.row i) (B.col j)).1
  rw [← he]
  by_cases hx : B.row i = u
  · have hy : B.col j ≠ v := fun e => hij ((B.diagonal i j).mp (hx.symm ▸ e.symm ▸ hu))
    exact add_pos_of_nonneg_of_pos (a.nonneg _ _) (b.positive _ _ hy)
  exact add_pos_of_pos_of_nonneg (a.positive _ _ hx) (b.nonneg _ _)

end Loss
end Applications.Matroid.FieldPlucker
