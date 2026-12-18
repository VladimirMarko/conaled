import Examples.MatroidGapFamily

/-! # An unbounded cost of imposing minimum trellis width -/
set_option autoImplicit false
set_option warningAsError true
namespace Examples.MatroidTrellisGap
open Applications.Matroid TrellisOrder FieldPlucker FieldPlucker.CodeTrellis SyndromeDecoder
variable (t : ℕ)

theorem size : Fintype.card (Label t) = 2*t + 11 := by
  rw [Fintype.card_sigma]
  simp [Class,Fin.sum_univ_succ,copies]
  omega

theorem width : (optimize (index t) (columns t) .peak).value = 2 := by
  obtain ⟨e,he⟩ := realized t narrow_order
  apply le_antisymm
  · refine (minimum (index t) (columns t) .peak e).trans ?_
    rw [he,price_expand t _ narrow_order,widths,narrow_line]
  have hl := lower t _ (nodup_order (index t) (columns t) .peak) (covers _ _ _)
  exact hl.1.trans_eq (optimal _ _ _).exact_value.symm

theorem work : (optimize (index t) (columns t) .tests).value = min (66 + 12*t) (74 + 8*t) := by
  apply le_antisymm
  · apply le_min
    · obtain ⟨e,he⟩ := realized t narrow_order
      refine (minimum (index t) (columns t) .tests e).trans ?_
      rw [he,price_expand t _ narrow_order,tests_line,narrow_line,Nat.mul_comm t]
    obtain ⟨e,he⟩ := realized t wide_order
    refine (minimum (index t) (columns t) .tests e).trans ?_
    rw [he,price_expand t _ wide_order,tests_line,wide_line,Nat.mul_comm t]
  have hl := lower t _ (nodup_order (index t) (columns t) .tests) (covers _ _ _)
  exact hl.2.1.trans_eq (optimal _ _ _).exact_value.symm

theorem capped : (bestAtPeak (index t) (columns t)).value = 66 + 12*t := by
  let f : Label t → Bit → ℤ := fun _ _ => 0
  apply le_antisymm
  · obtain ⟨e,he⟩ := realized t narrow_order
    have hw : orderWidth e (code t) = (optimize (index t) (columns t) .peak).value := by
      rw [width,← peak_eq,he,price_expand t _ narrow_order,widths,narrow_line]
    refine (constrained_minimum (index t) (columns t) f e hw).trans ?_
    rw [tests_eq,he,price_expand t _ narrow_order,tests_line,narrow_line,Nat.mul_comm t]
  rw [← constrained_tests (index t) (columns t) f,tests_eq]
  let e := permutation (index t) (columns t) (constrained (index t) (columns t))
  apply (lower t (List.ofFn e) (List.nodup_ofFn.mpr e.injective)
    (fun x => List.mem_ofFn.mpr (e.surjective x))).2.2
  rw [peak_eq]
  exact ((constrained_peak (index t) (columns t)).trans (width t)).le

/-- The additive gap is positive starting at t = 3 (17 labels). -/
theorem gap :
    (bestAtPeak (index t) (columns t)).value =
      (optimize (index t) (columns t) .tests).value + (4*t - 8) := by
  rw [capped,work]
  omega

/-- For every requested gap, one binary code forces at least that many
extra candidate tests at minimum width, independently of the symbol costs. -/
theorem unbounded (n : ℕ) :
    ∃ (u : ℕ) (e : Fin (Fintype.card (Label u)) ≃ Label u),
      orderWidth e (code u) = 3 ∧
      ∀ fee : Label u → Bit → ℤ,
        tests (index u) (columns u) fee (List.ofFn e) =
          (optimize (index u) (columns u) .tests).value ∧
        ∀ a : Fin (Fintype.card (Label u)) ≃ Label u, orderWidth a (code u) = 2 →
          tests (index u) (columns u) fee (List.ofFn e) + n ≤
            tests (index u) (columns u) fee (List.ofFn a) := by
  let u := n + 3
  obtain ⟨e,he⟩ := realized u wide_order
  refine ⟨u,e,?_,fun fee => ?_⟩
  · rw [← peak_eq,he,price_expand u _ wide_order,widths,wide_line]
  have ht : tests (index u) (columns u) fee (List.ofFn e) =
      (optimize (index u) (columns u) .tests).value := by
    rw [tests_eq,he,price_expand u _ wide_order,tests_line,wide_line,work]
    dsimp [u]
    omega
  refine ⟨ht,fun a ha => ?_⟩
  rw [ht]
  refine le_trans ?_ (constrained_minimum (index u) (columns u) fee a (ha.trans (width u).symm))
  rw [gap]
  dsimp [u]
  omega

example : (bestAtPeak (index 3) (columns 3)).value = 102 ∧
    (optimize (index 3) (columns 3) .tests).value = 98 := by
  rw [capped,work]
  decide

end Examples.MatroidTrellisGap
