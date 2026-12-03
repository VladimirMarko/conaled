import Applications.Matroid.InitialCoefficients

/-! # Ordinary null ideals need not be closed under fusion -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.Coefficients

/-- Fusion cancels a chosen pair of opposite summands across two null sums. -/
inductive FusionClosure {B : Type*} [CommMonoidWithZero B] [NullRelation B] [Band B] :
    Multiset B → Prop
  | of_null {s} : IsNull s → FusionClosure s
  | fuse {a : B} {s t} : FusionClosure (a ::ₘ s) →
      FusionClosure (Band.negative a ::ₘ t) → FusionClosure (s + t)

namespace FusionCounterexample
abbrev Signs := InitialBand.Carrier
abbrev ε : Signs := InitialBand.epsilon

@[simp] theorem epsilon_ne_zero : ε ≠ 0 := by
  intro h
  have := congrArg InitialBand.toTractMonoid h
  simp at this
@[simp] theorem epsilon_ne_one : ε ≠ 1 := by
  intro h
  have := congrArg (fun a => InitialTract.evaluation (InitialBand.toTractMonoid a)) h
  norm_num [InitialTract.evaluation_epsilon] at this
@[simp] theorem negative_one : Band.negative (1 : Signs) = ε := FreeBand.negative_one _
@[simp] theorem epsilon_squared : ε * ε = 1 := by
  rw [← negative_one]
  exact Band.negative_one_mul_self
@[simp] theorem negative_epsilon : Band.negative ε = 1 := by
  rw [← negative_one, Band.negative_negative]

/-- Counts of opposite pairs and the two mixed ternaries. -/
def Counts (s : Multiset Signs) : Prop := ∃ a b c : ℕ,
  s.count 1 = a + 2*b + c ∧ s.count ε = a + b + 2*c

private theorem counts_empty : Counts 0 := ⟨0,0,0,by simp⟩
private theorem counts_zero (s : Multiset Signs) : Counts (0 ::ₘ s) ↔ Counts s := by
  simp [Counts]
private theorem counts_add {s t : Multiset Signs} (h : Counts s) (k : Counts t) : Counts (s+t) := by
  obtain ⟨a,b,c,hp,hn⟩ := h
  obtain ⟨d,e,f,kp,kn⟩ := k
  refine ⟨a+d,b+e,c+f,?_,?_⟩ <;> simp only [Multiset.count_add] <;> omega

private theorem count_epsilon_map (s : Multiset Signs) :
    (s.map (ε * ·)).count 1 = s.count ε ∧ (s.map (ε * ·)).count ε = s.count 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rcases InitialBand.cases_sign a with rfl | rfl | rfl <;>
      simp [epsilon_squared, epsilon_ne_one, Ne.symm epsilon_ne_one,
        ih.1, ih.2]

private theorem counts_scale (x : Signs) {s : Multiset Signs} (h : Counts s) :
    Counts (s.map (x * ·)) := by
  rcases InitialBand.cases_sign x with rfl | rfl | rfl
  · refine ⟨0,0,0,?_,?_⟩ <;> simp [Multiset.mem_replicate]
  · simpa using h
  · obtain ⟨a,b,c,hp,hn⟩ := h
    obtain ⟨h1,h2⟩ := count_epsilon_map s
    refine ⟨a,c,b,?_,?_⟩
    · rw [show (s.map (InitialBand.epsilon * ·)).count 1 = s.count ε from h1]; omega
    · rw [show (s.map (InitialBand.epsilon * ·)).count ε = s.count 1 from h2]; omega

private theorem counts_pair (x : Signs) : Counts (x ::ₘ ε*x ::ₘ 0) := by
  rcases InitialBand.cases_sign x with rfl | rfl | rfl
  · exact (counts_zero _).mpr ((counts_zero _).mpr counts_empty)
  · refine ⟨1,0,0,?_,?_⟩ <;> simp [epsilon_ne_one, Ne.symm epsilon_ne_one]
  · refine ⟨1,0,0,?_,?_⟩ <;> simp [epsilon_ne_one, Ne.symm epsilon_ne_one]

private theorem counts_of_null {s : Multiset Signs} (h : IsNull s) : Counts s := by
  change SignedNull.Closure ε s at h
  induction h with
  | empty => exact counts_empty
  | zero_cons _ ih => exact (counts_zero _).mpr ih
  | zero_remove _ ih => exact (counts_zero _).mp ih
  | pair x => exact counts_pair x
  | add _ _ ih ik => exact counts_add ih ik
  | scale x _ ih => exact counts_scale x ih

private theorem binary_eq {x y : Signs} (h : Counts (x ::ₘ Band.negative y ::ₘ 0)) : x = y := by
  obtain ⟨a,b,c,hp,hn⟩ := h
  rcases InitialBand.cases_sign x with rfl | rfl | rfl <;>
    rcases InitialBand.cases_sign y with rfl | rfl | rfl <;>
    simp [epsilon_ne_one, Ne.symm epsilon_ne_one,
      epsilon_ne_zero, Ne.symm epsilon_ne_zero] at hp hn ⊢ <;> omega

/-- An ordinary null ideal invariant; binary substitution is equality here. -/
def countIdeal : NullIdeal Signs where
  holds := Counts
  contains := counts_of_null
  add := counts_add
  scale := counts_scale
  zero_cons := counts_zero
  substitute h k := by rw [binary_eq h]; exact k

/-- The two mixed ternaries; opposite pairs are already null in the initial band. -/
def Generators (s : Multiset Signs) : Prop :=
  s = 1 ::ₘ 1 ::ₘ ε ::ₘ 0 ∨ s = 1 ::ₘ ε ::ₘ ε ::ₘ 0

def ordinaryIdeal : NullIdeal Signs := NullIdeal.generated Generators

private theorem generators_counts {s : Multiset Signs} (h : Generators s) : Counts s := by
  rcases h with rfl | rfl
  · refine ⟨0,1,0,?_,?_⟩ <;> simp [epsilon_ne_one, Ne.symm epsilon_ne_one]
  · refine ⟨0,0,1,?_,?_⟩ <;> simp [epsilon_ne_one, Ne.symm epsilon_ne_one]

theorem counts_of_ordinary {s : Multiset Signs} (h : ordinaryIdeal.holds s) : Counts s :=
  h countIdeal (fun _ hs => generators_counts hs)

theorem ordinary_binary_iff (a b : Signs) : ordinaryIdeal.rel a b ↔ a = b :=
  ⟨fun h => binary_eq (counts_of_ordinary h), fun h => h ▸ ordinaryIdeal.rel_refl a⟩

/-- The actual quotient by the ordinary generated null ideal. -/
abbrev Carrier := ordinaryIdeal.Quotient

def coefficient : Signs →*₀ Carrier := ordinaryIdeal.quotientMap

theorem coefficient_injective : Function.Injective coefficient := by
  intro a b h
  exact (ordinary_binary_iff a b).mp ((ordinaryIdeal.quotientMap_eq_iff a b).mp h)

abbrev positive : Carrier := coefficient 1
abbrev negative : Carrier := coefficient ε

@[simp] theorem negative_positive : Band.negative positive = negative := by
  exact ((ordinaryIdeal.projection).map_bandNegative 1).symm.trans
    (congrArg coefficient negative_one)

theorem mixed_positive_null : IsNull (positive ::ₘ positive ::ₘ negative ::ₘ 0) := by
  exact (ordinaryIdeal.null_map_iff _).mpr (NullIdeal.generated_contains (Or.inl rfl))

theorem mixed_negative_null : IsNull (positive ::ₘ negative ::ₘ negative ::ₘ 0) := by
  exact (ordinaryIdeal.null_map_iff _).mpr (NullIdeal.generated_contains (Or.inr rfl))

/-- Ordinary null-ideal generation does not cancel a summand between two null sums. -/
theorem four_not_null : ¬ IsNull (positive ::ₘ positive ::ₘ positive ::ₘ negative ::ₘ 0) := by
  intro h
  have ho := (ordinaryIdeal.null_map_iff (1 ::ₘ 1 ::ₘ 1 ::ₘ ε ::ₘ 0)).mp h
  obtain ⟨a,b,c,hp,hn⟩ := counts_of_ordinary ho
  simp [epsilon_ne_one, Ne.symm epsilon_ne_one] at hp hn
  omega

/-- Fusion of two copies of the positive mixed ternary adds the missing relation. -/
theorem four_fusion : FusionClosure (positive ::ₘ positive ::ₘ positive ::ₘ negative ::ₘ 0) := by
  have h := FusionClosure.fuse (a := positive)
    (s := positive ::ₘ negative ::ₘ 0) (t := positive ::ₘ positive ::ₘ 0)
    (FusionClosure.of_null mixed_positive_null)
    (FusionClosure.of_null (by
      rw [negative_positive]
      simpa only [Multiset.cons_swap] using mixed_positive_null))
  simpa only [Multiset.cons_add, Multiset.zero_add, Multiset.cons_swap] using h

end FusionCounterexample
end Applications.Matroid.Coefficients
