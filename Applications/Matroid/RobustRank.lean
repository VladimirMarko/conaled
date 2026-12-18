import Applications.Matroid.SeparableLoss
import Mathlib.Tactic.Linarith

/-! # Uniform approximation below half a mismatch penalty

A partial answer to Sheshadri v1, Remark 7(ii)–(iii). The minimum rank
over admissible perturbations is attained by the exact distance. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FieldPlucker
open scoped Classical
variable {X Y : Type*} (D : X → Y → ℝ)

def Close (ε : ℝ) (M : X → Y → ℝ) := ∀ x y, |M x y - D x y| ≤ ε

def approxRank (rank : (X → Y → ℝ) → ℕ) (ε : ℝ) :=
  sInf (rank '' {M | Close D ε M})

theorem row_terms [Finite X] : RealTerms D (Nat.card X) := by
  let e := Finite.equivFin X
  refine ⟨fun i x => if i = e x then 0 else ⊤,fun i y => ↑(D (e.symm i) y),
    fun x y => ⟨⟨e x,by simp⟩,?_⟩⟩
  rintro _ ⟨i,rfl⟩
  by_cases h : i = e x <;> simp [h]

variable {D} {n : ℕ}

theorem TropicalMinor.bounds [Finite X] (h : TropicalMinor D n) :
    n ≤ tropicalRank D ∧ n ≤ minPlusRank D := by
  have ht := row_terms D
  exact ⟨le_csSup ⟨_,fun _ g => TropicalMinor.le_terms g ht⟩ h,
    h.le_terms (Nat.sInf_mem (s := {m | RealTerms D m}) ⟨_,ht⟩)⟩

namespace Loss
variable [Finite X] [Finite Y] {R : X → Y → Prop} {a : Loss X} {b : Loss Y}
  (B : Blocks R n) [NeZero n] {δ ε : ℝ}

include B
theorem robust_minor (ha : a.GapAt δ) (hb : b.GapAt δ) (he : ε < δ / 2)
    {M : X → Y → ℝ} (hm : Close (distance a b R) ε M) :
    TropicalMinor M n := by
  refine B.minor fun i j h => ?_
  have hx := (abs_le.mp (hm (B.row i) (B.col i))).2
  rw [zero a b ((B.diagonal i i).mpr rfl)] at hx
  have hy := (abs_le.mp (hm (B.row i) (B.col j))).1
  have hc := separated a b B (mt (B.diagonal i j).mp h) ha hb
  linarith

theorem robust (ha : a.GapAt δ) (hb : b.GapAt δ) (h0 : 0 ≤ ε) (he : ε < δ / 2) :
    approxRank (distance a b R) tropicalRank ε = n ∧
    approxRank (distance a b R) minPlusRank ε = n := by
  have h : Close (distance a b R) ε (distance a b R) := fun x y => by simpa using h0
  obtain ⟨ht,hf⟩ := ranks a b B
  constructor
  · apply IsLeast.csInf_eq
    refine ⟨⟨_,h,ht⟩,?_⟩
    rintro _ ⟨M,hm,rfl⟩
    exact (robust_minor B ha hb he hm).bounds.1
  apply IsLeast.csInf_eq
  refine ⟨⟨_,h,hf⟩,?_⟩
  rintro _ ⟨M,hm,rfl⟩
  exact (robust_minor B ha hb he hm).bounds.2

end Loss
end Applications.Matroid.FieldPlucker
