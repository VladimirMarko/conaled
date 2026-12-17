import Applications.Matroid.ShortPlucker
import Applications.Matroid.FieldRepresentation
import Applications.Matroid.FusionClosure

/-! # A weak projective point whose long relation needs fusion -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidShortNull
open Applications.Matroid FieldPlucker Coefficients ShortNull

def columns : Fin 6 → Fin 3 → ℚ :=
  ![![1,0,0],![0,1,0],![0,0,1],![1,1,1],![0,1,-1],![1,-1,0]]

theorem full : ∃ b, minor columns b ≠ 0 := by
  refine ⟨![0,1,2],?_⟩
  change (Matrix.of (fun i j ↦ columns (![0,1,2] i) j)).det ≠ 0
  rw [Matrix.det_fin_three]
  decide +kernel

def point := restrict (maximalMinors columns full)

theorem weak : point.Weak :=
  (weak_iff point).mp (maximalMinors_strong columns full).weak

theorem image_strong : (point.map (forget ℚ)).Strong := maximalMinors_strong columns full

def x : Fin 4 → Fin 6 := ![0,1,2,3]
def y : Fin 2 → Fin 6 := ![4,5]

theorem terms :
    (maximalMinors columns full).relationTerms x y = ![1,1,1,-3] := by
  funext i
  have det (t : Fin 3 → Fin 6) :
      minor columns t = (Matrix.of (fun i j ↦ columns (t i) j)).det := rfl
  simp only [PluckerCoordinates.relationTerms,field_epsilon,maximalMinors_apply,det,
    Matrix.det_fin_three]
  fin_cases i <;> decide +kernel

def four : Multiset ℚ := 1 ::ₘ 1 ::ₘ 1 ::ₘ (-3) ::ₘ 0

theorem missing : ¬ Generated four := by
  intro h
  obtain ⟨t,ht,hne,hz,hn⟩ := h.subsum (by simp [four])
  have hc : ∀ a ∈ t, a ≠ 0 := by
    intro a ha
    have := Multiset.subset_of_le ht ha
    simp [four] at this
    rcases this with rfl | rfl <;> norm_num
  have he : nonzeroCount t = t.card := by
    let : DecidableEq ℚ := fun _ _ ↦ Classical.propDecidable _
    unfold nonzeroCount
    rw [Multiset.countP_eq_card]
    exact hc
  have test : ∀ s ∈ four.powerset, s ≠ 0 → s.card ≤ 3 → s.sum ≠ 0 := by decide +kernel
  exact test t (Multiset.mem_powerset.mpr ht) hne (he ▸ hn) hz

theorem not_strong : ¬ point.Strong := by
  intro h
  have hr := h x y
  have he : Multiset.map (forget ℚ) (Finset.univ.val.map (point.relationTerms x y)) = four := by
    rw [Multiset.map_map,← show (maximalMinors columns full).relationTerms x y =
      forget ℚ ∘ point.relationTerms x y from funext (point.relationTerms_map (forget ℚ) x y),terms]
    decide +kernel
  apply missing
  rw [← he]
  exact (Multiset.map_id (α := ℚ) _).symm ▸ (show Generated (F := ℚ) _ from hr)

/-- Reinterpret a rational as an element of the short-generated idyll. -/
def lift : ℚ →*₀ ShortNull ℚ := MonoidWithZeroHom.id ℚ

theorem preserves : Preserves lift := by
  intro s hs hn
  have h : Generated s := .short hs hn
  exact (Multiset.map_id s).symm ▸ h

/-- The identity on elements lifts the strong field example to the weak
point above, despite the failure to preserve all null sums. -/
theorem lift_point :
    weakMap lift preserves (WeakCoefficientMatroid.mk (point.map (forget ℚ)) image_strong.weak) =
      WeakCoefficientMatroid.mk point weak := by
  let P := WeakCoefficientMatroid.mk point weak
  change weakMap lift preserves (weakEquiv P) = P
  unfold weakMap
  rw [Equiv.symm_apply_apply]
  exact WeakCoefficientMatroid.map_id P

theorem no_extension : ¬ ∃ f : Hom ℚ (ShortNull ℚ), ∀ a, f a = lift a := by
  rintro ⟨f,hf⟩
  have h : IsNull four := by change four.sum = 0; decide +kernel
  have hm := f.map_null h
  change IsNull (four.map (fun a ↦ f a)) at hm
  rw [funext hf] at hm
  exact missing (show Generated four from (Multiset.map_id four) ▸ hm)

/-- Fusion cancels the two occurrences of ±2 in a pair of short sums. -/
theorem fused : FusionClosure (four.map lift) := by
  have hn : Band.negative (lift (-2)) = lift 2 := by
    apply Eq.symm
    apply Band.eq_negative
    exact preserves ((-2) ::ₘ 2 ::ₘ 0)
      (by change ((-2) ::ₘ 2 ::ₘ (0 : Multiset ℚ)).sum = 0; decide +kernel)
      (by norm_num [nonzeroCount_cons])
  have h := FusionClosure.fuse (a := lift (-2))
    (s := lift 1 ::ₘ lift 1 ::ₘ 0) (t := lift 1 ::ₘ lift (-3) ::ₘ 0)
    (FusionClosure.of_null (preserves ((-2) ::ₘ 1 ::ₘ 1 ::ₘ 0)
      (by change ((-2) ::ₘ 1 ::ₘ 1 ::ₘ (0 : Multiset ℚ)).sum = 0; decide +kernel)
      (by norm_num [nonzeroCount_cons])))
    (FusionClosure.of_null (by
      rw [hn]
      exact preserves (2 ::ₘ 1 ::ₘ (-3) ::ₘ 0)
        (by change (2 ::ₘ 1 ::ₘ (-3) ::ₘ (0 : Multiset ℚ)).sum = 0; decide +kernel)
        (by norm_num [nonzeroCount_cons])))
  simpa only [four,Multiset.map_cons,Multiset.map_zero,Multiset.cons_add,Multiset.zero_add] using h

end Examples.MatroidShortNull
