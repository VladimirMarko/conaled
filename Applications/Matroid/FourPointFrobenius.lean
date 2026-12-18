import Applications.Matroid.FourPointExtension
import Applications.Matroid.FrobeniusReturn

/-! # The least field degree as a return through the substitution stabilizer -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FourPoint
open IntermediateField Module FiniteField Equiv
attribute [local instance] parameterAction
variable (k : Type*) [Field k] {K : Type*} [Field K] [Algebra k K]

def degree (x : Parameter K) := finrank k (adjoin k {x.val})

theorem degree_one (x : Parameter K) :
    degree k x = 1 ↔ x.val ∈ Set.range (algebraMap k K) := by
  rw [degree,FrobeniusReturn.degree_one,Set.singleton_subset_iff]

theorem rational_fiber {a : k} (x : Parameter K) (ha : invariant x = algebraMap k K a) :
    degree k x = 1 ↔ a ∈ Set.range unlabelledInvariant := by
  rw [degree_one,invariant_range (algebraMap k K) x ha]

variable [Fintype k]

def next (x : Parameter K) := extend (frobeniusAlgHom k K).toRingHom x

theorem next_val (x : Parameter K) : (next k x).val = x.val ^ Fintype.card k := rfl

theorem next_comm (σ : Perm (Fin 3)) (x : Parameter K) :
    next k (σ • x) = σ • next k x := extend_transform _ _ σ⁻¹

variable [Finite K]

theorem rational_iff (x : Parameter K) :
    invariant x ∈ Set.range (algebraMap k K) ↔ ∃ σ : Perm (Fin 3), next k x = σ • x := by
  rw [← FrobeniusReturn.fixed_iff]
  change (frobeniusAlgHom k K).toRingHom (invariant x) = _ ↔ _
  rw [← extend_invariant,eq_comm,invariant_eq_iff]
  constructor
  · rintro ⟨σ,h⟩
    exact ⟨σ⁻¹,by change next k x = transform (σ⁻¹)⁻¹ x; rw [inv_inv]; exact h.symm⟩
  rintro ⟨σ,h⟩
  exact ⟨σ⁻¹,h.symm⟩

theorem fix_iff (x : Parameter K) (n : ℕ) :
    x.val ^ (Fintype.card k ^ n) = x.val ↔ degree k x ∣ n := by
  rw [degree,FrobeniusReturn.degree_dvd]
  simp

omit [Fintype k] in
theorem degree_pos (x : Parameter K) : 0 < degree k x := finrank_pos

theorem least_degree (x : Parameter K) :
    IsLeast {n : ℕ | 0 < n ∧ x.val^(Fintype.card k ^ n) = x.val} (degree k x) :=
  ⟨⟨degree_pos k x,(fix_iff k x _).mpr dvd_rfl⟩,fun n h => Nat.le_of_dvd h.1 ((fix_iff k x n).mp h.2)⟩

theorem stabilizer_return (x : Parameter K) {σ : Perm (Fin 3)} (h : next k x = σ • x) (n : ℕ) :
    degree k x ∣ n ↔ σ^n ∈ substitutionStabilizer x := by
  have he : ((next k)^[n] x).val = x.val ^ (Fintype.card k ^ n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply',next_val,ih,← pow_mul,pow_succ]
  rw [← fix_iff,← he,← Subtype.ext_iff]
  exact FrobeniusReturn.return_iff (next_comm k) h n

theorem degree_cases (x : Parameter K) (h : invariant x ∈ Set.range (algebraMap k K)) :
    degree k x = 1 ∨ degree k x = 2 ∨ degree k x = 3 := by
  obtain ⟨σ,hσ⟩ := (rational_iff k x).mp h
  have hd (n : ℕ) (he : σ^n = 1) : degree k x ∣ n :=
    (stabilizer_return k x hσ n).mpr (he.symm ▸ Subgroup.one_mem _)
  have hp : σ^2 = 1 ∨ σ^3 = 1 := by
    rcases six_cases σ with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  rcases hp with h₂|h₃
  · exact ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp (hd _ h₂)).imp id Or.inl
  exact ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp (hd _ h₃)).imp id Or.inr

end Applications.Matroid.FourPoint
