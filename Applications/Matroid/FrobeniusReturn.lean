module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.GroupTheory.GroupAction.Basic

/-! # Return times for equivariant maps and finite field generators -/
public section
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FrobeniusReturn
open Module IntermediateField FiniteField

section
variable {G X : Type*} [Group G] [MulAction G X] {f : X → X} {g : G} {x : X}

/-- A return detects a stabilizer power, even in the presence of fixed points. -/
theorem return_iff (comm : ∀ a : G, ∀ y, f (a • y) = a • f y) (hx : f x = g • x) (n : ℕ) :
    f^[n] x = x ↔ g^n ∈ MulAction.stabilizer G x := by
  have he : f^[n] x = g^n • x := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply',ih,comm,hx,pow_succ,mul_smul]
  rw [he,MulAction.mem_stabilizer_iff]

theorem returns [Finite G] (comm : ∀ a : G, ∀ y, f (a • y) = a • f y) (hx : f x = g • x) :
    ∃ n : ℕ, 0 < n ∧ n ∣ Nat.card G ∧ f^[n] x = x :=
  ⟨orderOf g,orderOf_pos g,orderOf_dvd_natCard g,
    (return_iff comm hx _).mpr (by rw [pow_orderOf_eq_one]; exact Subgroup.one_mem _)⟩
end

variable (k : Type*) [Field k] [Fintype k] {K : Type*} [Field K] [Algebra k K] [Finite K]

theorem degree_dvd (S : Set K) (n : ℕ) :
    finrank k (adjoin k S) ∣ n ↔ ∀ x ∈ S, x^(Fintype.card k ^ n) = x := by
  rw [← orderOf_frobeniusAlgHom,orderOf_dvd_iff_pow_eq_one]
  have he (x : adjoin k S) :
      (frobeniusAlgHom k (adjoin k S) ^ n) x = x ↔
        x.val^(Fintype.card k ^ n) = x.val := by
    rw [AlgHom.coe_pow,coe_frobeniusAlgHom,pow_iterate]
    exact Subtype.ext_iff
  constructor
  · intro h x hx
    exact (he ⟨x,subset_adjoin k S hx⟩).mp (DFunLike.congr_fun h _)
  intro h
  exact adjoin_algHom_ext k (fun x hx => (he _).mpr (h x hx))

omit [Fintype k] [Finite K] in
theorem degree_one (S : Set K) :
    finrank k (adjoin k S) = 1 ↔ S ⊆ Set.range (algebraMap k K) := by
  rw [IntermediateField.finrank_eq_one_iff,← le_bot_iff,adjoin_le_iff]
  exact forall_congr' fun _ => imp_congr_right fun _ => mem_bot

theorem fixed_iff (x : K) :
    x^Fintype.card k = x ↔ x ∈ Set.range (algebraMap k K) := by
  simpa using (degree_dvd k {x} 1).symm.trans (Nat.dvd_one.trans (degree_one k {x}))

end Applications.Matroid.FrobeniusReturn
