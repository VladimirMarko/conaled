import Applications.Convolution.Finite
import Applications.Matroid.SyndromeOptimal
import Mathlib.Algebra.Tropical.Basic

/-! # Finite min-plus convolution for signed binary losses

Use multiplicative notation only at the convolution interface. A coordinate
offers two terms even when both bits contribute the same syndrome. -/
set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.SyndromeDecoder
open FieldPlucker ColumnReduction MinTropical Finset Convolution.Finite
variable {E : Type*} {r : ℕ} (v : E → Fin r → Bit) (fee : E → Bit → ℤ)

abbrev Cost := MinTropical (WithTop ℤ)
abbrev Index (r : ℕ) := Multiplicative (Fin r → Bit)

local instance : HasMulAntidiagonal (Index r) := finiteAntidiagonal _

def factor (e : E) (z : Index r) : Cost :=
  ∑ b : Bit, if b • v e = z.toAdd then trop ↑(fee e b) else 0

def product : List E → Index r → Cost
  | [] => Convolution.Finite.unit
  | e :: xs => convolution (factor v fee e) (product xs)

def score (xs : List E) (z : Fin r → Bit) : WithTop ℤ :=
  untrop (product v fee xs (.ofAdd z))

private theorem sum_le {A : Type*} (s : Finset A) (f : A → Cost) (t : ℤ) :
    untrop (∑ a ∈ s, f a) ≤ ↑t ↔ ∃ a ∈ s, untrop (f a) ≤ ↑t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha,untrop_add,min_le_iff,ih]; simp

theorem score_cons (e : E) (xs : List E) (z : Fin r → Bit) (t : ℤ) :
    score v fee (e :: xs) z ≤ ↑t ↔
      ∃ b y, y + b • v e = z ∧ ↑(fee e b) + score v fee xs y ≤ ↑t := by
  simp only [score,product,convolution,sum_le,mem_mulAntidiagonal,factor,sum_mul]
  constructor
  · rintro ⟨⟨a,c⟩,h,b,_,hb⟩
    by_cases he : b • v e = a.toAdd
    · rw [ite_eq_left he,untrop_mul,untrop_trop] at hb
      exact ⟨b,c.toAdd,by rw [he,add_comm]; exact congrArg Multiplicative.toAdd h,hb⟩
    simp [he] at hb
  rintro ⟨b,y,rfl,hy⟩
  refine ⟨(.ofAdd (b • v e),.ofAdd y),?_,b,mem_univ _,?_⟩
  · exact congrArg Multiplicative.ofAdd (add_comm _ _)
  simpa using hy

variable [Fintype E]

theorem score_le {xs : List E} (hd : xs.Nodup) (z : Fin r → Bit) (t : ℤ) :
    score v fee xs z ≤ ↑t ↔ ∃ w, contribution v (labels xs) w = z ∧ price fee xs w ≤ t := by
  induction xs generalizing z t with
  | nil =>
    have hzero : columnMap v (fun _ => 0) = 0 := map_zero _
    by_cases hz : z = 0
    · subst z; simp [score,product,Convolution.Finite.unit,contribution,hzero,price]
    simp [score,product,Convolution.Finite.unit,contribution,hzero,price,hz,Ne.symm hz]
  | cons e xs ih =>
    classical
    obtain ⟨he,hd⟩ := List.nodup_cons.mp hd
    rw [score_cons]
    constructor
    · rintro ⟨b,y,rfl,h⟩
      have hle : score v fee xs y ≤ ↑(t - fee e b) := by
        cases hs : score v fee xs y with
        | top => simp [hs] at h
        | coe a =>
          rw [hs,← WithTop.coe_add,WithTop.coe_le_coe] at h
          rw [WithTop.coe_le_coe]; omega
      obtain ⟨w,hw,hp⟩ := (ih hd y _).mp hle
      let u := Function.update w e b
      have hu : Set.EqOn u w (labels xs) := fun i hi =>
        Function.update_of_ne (show i ≠ e from fun h => he (h ▸ hi)) _ _
      have hcon : contribution v (labels xs) u = y :=
        (congrArg (columnMap v) (Set.indicator_congr hu)).trans hw
      have hprice : price fee xs u = price fee xs w :=
        congrArg List.sum (List.map_congr_left fun i hi => congrArg (fee i) (hu hi))
      refine ⟨u,?_,?_⟩
      · rw [labels_cons,contribution_insert v _ he,hcon,show u e = b from Function.update_self _ _ _]
      change fee e (u e) + price fee xs u ≤ t
      rw [hprice,show u e = b from Function.update_self _ _ _]; omega
    rintro ⟨w,rfl,h⟩
    refine ⟨w e,contribution v (labels xs) w,by rw [labels_cons,contribution_insert v _ he],?_⟩
    have hh := (ih hd _ (price fee xs w)).mpr ⟨w,rfl,le_rfl⟩
    apply (add_le_add le_rfl hh).trans
    rw [← WithTop.coe_add,WithTop.coe_le_coe]
    simpa only [price,List.map_cons,List.sum_cons] using h

theorem score_perm {xs ys : List E} (hd : xs.Nodup) (h : xs.Perm ys) :
    score v fee xs = score v fee ys := by
  have hl : labels xs = labels ys := Set.ext fun _ => h.mem_iff
  have ht (z t) : score v fee xs z ≤ ↑(t : ℤ) ↔ score v fee ys z ≤ ↑t := by
    rw [score_le v fee hd,score_le v fee (h.nodup_iff.mp hd),hl]
    exact exists_congr fun w => and_congr_right fun _ =>
      by rw [price,price,(h.map fun e => fee e (w e)).sum_eq]
  funext z
  apply le_antisymm
  · cases hy : score v fee ys z with
    | top => exact le_top
    | coe t => exact (ht z t).mpr hy.le
  cases hx : score v fee xs z with
  | top => exact le_top
  | coe t => exact (ht z t).mp hx.le

end Applications.Matroid.SyndromeDecoder
