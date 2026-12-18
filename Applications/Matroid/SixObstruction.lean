import Applications.Matroid.SixRelations

/-! # A support obstruction from complementary products -/
set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.SixRelations
open Coefficients ShortNull
variable {K : Type*} [Field K]

/-- The products for 045, 023, 013, 012, 025, 034 and 014, each
multiplied by the minor on the increasing complementary triple. -/
private theorem obstruction {a b c d f g h : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (hf : f ≠ 0) (hg : g ≠ 0) (hh : h ≠ 0)
    (h05 : -f - a = 0) (h14 : -h + f + b = 0) (h03 : c - b - g = 0)
    (h45 : Generated (-a ::ₘ b ::ₘ -c ::ₘ d ::ₘ 0))
    (h25 : Generated (-f ::ₘ g ::ₘ h ::ₘ -c ::ₘ 0)) : (2 : K) = 0 := by
  obtain ⟨hs,hp⟩ := (generated_four_iff (neg_ne_zero.mpr ha) hb (neg_ne_zero.mpr hc) hd).mp h45
  have he : -a - c = 0 := by
    rcases hp with e|e|e
    · exact (hh (by linear_combination e - h14 - h05)).elim
    · simpa only [sub_eq_add_neg] using e
    exact (hg (by linear_combination e - hs - h03)).elim
  have hq := ((generated_four_iff (neg_ne_zero.mpr hf) hg hh (neg_ne_zero.mpr hc)).mp h25).2
  rcases hq with e|e|e
  · exact (hb (by linear_combination h05 - he - h03 - e)).elim
  · exact (hb (by linear_combination e + h14)).elim
  apply (mul_eq_zero.mp (show 2 * c = 0 by linear_combination h05 - he - e)).resolve_right hc

/-- Only these two missing triples and the listed nonvanishing products
are used. No choice of chart or rescaling enters the argument. -/
theorem two_eq_zero (P : PluckerCoordinates (ShortNull K) (Fin 6) 3) (hp : P.Strong)
    (h : let t := minor3 (P.map (forget K))
         t 0 1 5 = 0 ∧ t 1 2 4 = 0 ∧
         t 0 4 5 * t 1 2 3 ≠ 0 ∧ t 0 2 3 * t 1 4 5 ≠ 0 ∧
         t 0 1 3 * t 2 4 5 ≠ 0 ∧ t 0 1 2 * t 3 4 5 ≠ 0 ∧
         t 0 2 5 * t 1 3 4 ≠ 0 ∧ t 0 3 4 * t 1 2 5 ≠ 0 ∧
         t 0 1 4 * t 2 3 5 ≠ 0) : (2 : K) = 0 := by
  obtain ⟨h015,h124,ha,hb,hc,hd,hf,hg,hh⟩ := h
  apply obstruction ha hb hc hd hf hg hh
  · have h := (four P hp 1 2 3 4 0 5).sound
    rw [ring_null_iff] at h
    simp only [Multiset.sum_cons,Multiset.sum_zero,
      first_swap (P.map (forget K)) 0 1 5,
      first_swap (P.map (forget K)) 0 2 5,
      first_swap (P.map (forget K)) 0 4 5,h015,h124] at h
    linear_combination h
  · have h := (four P hp 0 2 3 5 1 4).sound
    rw [ring_null_iff] at h
    simp only [Multiset.sum_cons,Multiset.sum_zero,
      first_swap (P.map (forget K)) 1 2 4,
      first_swap (P.map (forget K)) 1 3 4,
      rotate (P.map (forget K)) 1 4 5,h124] at h
    linear_combination h
  · have h := (four P hp 1 2 4 5 0 3).sound
    rw [ring_null_iff] at h
    simp only [Multiset.sum_cons,Multiset.sum_zero,
      first_swap (P.map (forget K)) 0 1 3,
      first_swap (P.map (forget K)) 0 2 3,
      rotate (P.map (forget K)) 0 3 4,h124] at h
    linear_combination h
  · have h := four P hp 0 1 2 3 4 5
    simp only [neg_mul,mul_comm (minor3 (P.map (forget K)) 1 2 3)] at h ⊢
    exact h
  have h := four P hp 0 1 3 4 2 5
  simp only [first_swap (P.map (forget K)) 2 3 5,
    first_swap (P.map (forget K)) 2 4 5,neg_mul,mul_neg,neg_neg,
    mul_comm (minor3 (P.map (forget K)) 1 3 4)] at h ⊢
  exact h

end Applications.Matroid.SixRelations
