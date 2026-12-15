import Applications.Matroid.FourPointInvariant
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # The image of the unlabelled four-point invariant -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FourPoint
open Polynomial
variable {K : Type*} [Field K]

/-- The fiber over a prescribed value, with no extraneous roots at 0 or 1. -/
def fiberPolynomial (a : K) : K[X] :=
  (X^2 - X + 1)^3 - C a * (X^2 - X)^2

theorem natDegree_fiberPolynomial (a : K) : (fiberPolynomial a).natDegree = 6 := by
  have h : ((X : K[X])^2 - X).natDegree = 2 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    simp
  have h' : ((X : K[X])^2 - X + 1).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt, h]
    simp [h]
  rw [fiberPolynomial, natDegree_sub_eq_left_of_natDegree_lt, natDegree_pow, h']
  apply lt_of_le_of_lt (natDegree_C_mul_le _ _)
  rw [natDegree_pow, natDegree_pow, h, h']
  decide

theorem root_iff (a x : K) :
    (fiberPolynomial a).IsRoot x ↔ ∃ t : Parameter K, t.val = x ∧ invariant t = a := by
  rw [IsRoot.def]
  simp only [fiberPolynomial, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_C]
  rw [show (x^2-x)^2 = x^2 * (1-x)^2 by ring, sub_eq_zero]
  constructor
  · intro h
    have hx : x ≠ 0 := by rintro rfl; simp at h
    have h1 : x ≠ 1 := by rintro rfl; simp at h
    exact ⟨⟨x,hx,h1⟩, rfl, (div_eq_iff
      (mul_ne_zero (pow_ne_zero 2 hx) (pow_ne_zero 2 (sub_ne_zero.mpr h1.symm)))).mpr h⟩
  · rintro ⟨t, rfl, ht⟩
    exact (div_eq_iff (mul_ne_zero (pow_ne_zero 2 t.property.1)
      (pow_ne_zero 2 (sub_ne_zero.mpr t.property.2.symm)))).mp ht

theorem mem_range_unlabelledInvariant (a : K) :
    a ∈ Set.range unlabelledInvariant ↔ ∃ x, (fiberPolynomial a).IsRoot x := by
  constructor
  · rintro ⟨o,rfl⟩
    induction o using Quotient.inductionOn with
    | _ z => exact ⟨_, (root_iff _ _).mpr ⟨parameterEquiv z, rfl, rfl⟩⟩
  · rintro ⟨x,h⟩
    obtain ⟨t,_,ht⟩ := (root_iff _ _).mp h
    refine ⟨Quotient.mk _ (parameterEquiv.symm t), ?_⟩
    change invariant (parameterEquiv (parameterEquiv.symm t)) = _
    rwa [Equiv.apply_symm_apply]

/-- A section would give a self-injection of the field avoiding zero. -/
theorem not_surjective_of_finite [Finite K] :
    ¬ Function.Surjective (unlabelledInvariant (K := K)) := by
  intro h
  have hs : Function.Surjective (invariant (K := K)) := by
    intro a
    obtain ⟨x,hx⟩ := (mem_range_unlabelledInvariant a).mp (h a)
    obtain ⟨t,_,ht⟩ := (root_iff a x).mp hx
    exact ⟨t,ht⟩
  have hi := Subtype.val_injective.comp (Function.injective_surjInv hs)
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective hi 0
  exact (Function.surjInv hs x).property.1 hx

theorem unlabelledInvariant_surjective [IsAlgClosed K] :
    Function.Surjective (unlabelledInvariant (K := K)) := by
  intro a
  apply (mem_range_unlabelledInvariant a).mpr
  apply IsAlgClosed.exists_root
  intro he
  have hd := natDegree_fiberPolynomial a
  simp [natDegree, he] at hd

def unlabelledFieldEquiv [IsAlgClosed K] : Unlabelled K ≃ K :=
  Equiv.ofBijective unlabelledInvariant
    ⟨unlabelledInvariant_injective, unlabelledInvariant_surjective⟩

end Applications.Matroid.FourPoint
