import Applications.Matroid.SyndromeAssignments
import Applications.Convolution.CostCount

/-! # Counting minimum-cost words at a prescribed syndrome -/
set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.SyndromeDecoder
open FieldPlucker Convolution CostCount MinTropical Finset
variable {E : Type*} {r n : ℕ} (v : E → Fin r → Bit) (fee : E → Bit → ℤ)

def optimum (xs : List E) (z : Fin r → Bit) :=
  weighted v (fun e b => single (fee e b)) xs (.ofAdd z)

theorem weighted_min (xs : List E) :
    weighted v (fun e b => trop (↑(fee e b) : WithTop ℤ)) xs = product v fee xs := by
  induction xs with
  | nil => rfl
  | cons e xs ih => rw [weighted,product,ih]; rfl

theorem optimum_cost (xs : List E) (z : Fin r → Bit) :
    (optimum v fee xs z).cost = score v fee xs z := by
  change untrop (forget (weighted v (fun e b => single (fee e b)) xs (.ofAdd z))) = _
  rw [map_weighted]
  exact congrArg (fun f => untrop (f (.ofAdd z))) (weighted_min v fee xs)

variable [Fintype E] (e : Fin n ≃ E) (z : Fin r → Bit)

def OptimalWord (w : E → Bit) :=
  columnMap v w = z ∧ ∀ u, columnMap v u = z → ∑ i, fee i (w i) ≤ ∑ i, fee i (u i)

theorem optimalWord_iff (w : E → Bit) :
    OptimalWord v fee z w ↔ columnMap v w = z ∧
      (↑(∑ i, fee i (w i)) : WithTop ℤ) = score v fee (List.ofFn e) z := by
  have hd := List.nodup_ofFn.mpr e.injective
  have hc (i) : i ∈ List.ofFn e := List.mem_ofFn.mpr (e.surjective i)
  have h (t : ℤ) : score v fee (List.ofFn e) z ≤ ↑t ↔
      ∃ u, columnMap v u = z ∧ ∑ i, fee i (u i) ≤ t := by
    rw [score_le v fee hd]
    simp_rw [price_full fee hd hc,contribution,
      show ColumnReduction.labels (List.ofFn e) = Set.univ by ext; simp [hc],Set.indicator_univ]
  refine and_congr_right fun hw => ⟨fun hm => ?_,fun he u hu => ?_⟩
  · refine le_antisymm ?_ ((h _).mpr ⟨w,hw,le_rfl⟩)
    cases hs : score v fee (List.ofFn e) z with
    | top => exact le_top
    | coe t =>
      obtain ⟨u,hu,ht⟩ := (h _).mp hs.le
      exact WithTop.coe_le_coe.mpr ((hm u hu).trans ht)
  exact WithTop.coe_le_coe.mp (he.trans_le ((h _).mpr ⟨u,hu,le_rfl⟩))

private theorem single_sum (f : E → ℤ) :
    (∏ i, single (f i)) = single (∑ i, f i) := by
  classical
  generalize (univ : Finset E) = s
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih => rw [prod_insert ha,sum_insert ha,ih,single_add]

open scoped Classical in
theorem optimum_count [DecidableEq E] :
    (optimum v fee (List.ofFn e) z).count =
      #{w : E → Bit | OptimalWord v fee z w} := by
  let t := score v fee (List.ofFn e) z
  let f := fun w : E → Bit => if columnMap v w = z then single (∑ i, fee i (w i)) else 0
  have he : optimum v fee (List.ofFn e) z = ∑ w, f w := by
    rw [optimum,assignments]
    simp_rw [single_sum]; rfl
  have hc : (∑ w, f w).cost = t := he ▸ optimum_cost v fee (List.ofFn e) z
  have h := count_at univ f t hc.ge
  rw [ite_eq_left hc,← he] at h
  rw [h,← Nat.cast_id (#{w : E → Bit | OptimalWord v fee z w}),← sum_boole]
  refine sum_congr rfl fun w _ => ?_
  by_cases hw : columnMap v w = z
  · simp [f,hw,optimalWord_iff v fee e z,single,cost,count,t]
  simp [f,hw,optimalWord_iff v fee e z,show (0 : CostCount).count = 0 from rfl]

theorem unique_iff :
    (optimum v fee (List.ofFn e) z).count = 1 ↔ ∃! w, OptimalWord v fee z w := by
  classical
  rw [optimum_count,card_eq_one]
  constructor
  · rintro ⟨w,h⟩
    have he (u) : OptimalWord v fee z u ↔ u = w := by
      simpa using (Finset.ext_iff.mp h u)
    exact ⟨w,(he w).mpr rfl,fun u => (he u).mp⟩
  rintro ⟨w,hw,hu⟩
  exact ⟨w,by ext u; simp; exact ⟨hu u,fun h => h.symm ▸ hw⟩⟩

theorem assignment_count [DecidableEq E] :
    weighted v (fun _ _ => (1 : ℕ)) (List.ofFn e) (.ofAdd z) =
      #{w : E → Bit | columnMap v w = z} := by
  rw [assignments]
  simp [sum_boole]

end Applications.Matroid.SyndromeDecoder
