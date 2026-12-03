import SquareKit.EtaleNilLift
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Etale.Pi

/-! A non-Noetherian target whose nilradical is not nilpotent, and an actual
finite étale lifting problem through that ideal. -/
set_option autoImplicit false
namespace EtaleNilControl
abbrev B := (n : ℕ) → ZMod (2 ^ (n + 1))
def spike (n : ℕ) : B := fun i ↦ if i = n then 2 else 0

lemma spike_nilpotent (n : ℕ) : IsNilpotent (spike n) := by
  refine ⟨n + 1, ?_⟩
  funext i
  by_cases h : i = n
  · subst i
    simp only [Pi.pow_apply, spike, ite_true, Pi.zero_apply]
    exact ZMod.natCast_pow_eq_zero_of_le 2 le_rfl
  · simp [spike, h]

lemma spike_pow_ne (n : ℕ) : spike n ^ n ≠ 0 := by
  intro h
  have hh := congrFun h n
  simp only [Pi.pow_apply, spike, ite_true, Pi.zero_apply] at hh
  have hc : ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) = 0 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hh
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp hc
  have := Nat.le_of_dvd (by positivity : 0 < 2 ^ n) hd
  have : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n)
  omega

lemma nilradical_not_nilpotent : ¬ IsNilpotent (nilradical B) := by
  rintro ⟨n, hn⟩
  have hmem : spike n ^ n ∈ (nilradical B) ^ n :=
    Ideal.pow_mem_pow (show spike n ∈ nilradical B from mem_nilradical.mpr (spike_nilpotent n)) n
  rw [hn] at hmem
  exact spike_pow_ne n hmem
end EtaleNilControl

namespace EtaleNilControl
abbrev A := Fin 2 → ℤ

def parityMap : A →ₐ[ℤ] B :=
  AlgHom.pi fun n ↦ (Algebra.ofId ℤ (ZMod (2 ^ (n + 1)))).comp
    (Pi.evalAlgHom ℤ (fun _ : Fin 2 ↦ ℤ) ⟨n % 2, Nat.mod_lt _ (by decide)⟩)

example : Algebra.Etale ℤ A := inferInstance

-- The arbitrary nil-ideal theorem supplies the lift through a nonnilpotent kernel.
theorem parity_unique_lift :
    ∃! l : A →ₐ[ℤ] B, (Ideal.Quotient.mkₐ ℤ (nilradical B)).comp l =
      (Ideal.Quotient.mkₐ ℤ (nilradical B)).comp parityMap :=
  Algebra.FormallyEtale.existsUnique_lift_nil (nilradical B) le_rfl _

lemma not_noetherian : ¬ IsNoetherianRing B := by
  intro h
  let := h
  have hfg : (nilradical B).FG := IsNoetherian.noetherian _
  exact nilradical_not_nilpotent
    (hfg.isNilpotent_iff_le_nilradical.mpr le_rfl)
end EtaleNilControl

namespace EtaleNilControl
/-- The étale algebra map uses both factors; it is not one fixed projection. -/
lemma parityMap_uses_both_factors :
    parityMap (fun i ↦ (i.val : ℤ)) 0 = 0 ∧
    parityMap (fun i ↦ (i.val : ℤ)) 1 = 1 := by
  change ((0 : ℤ) : ZMod 2) = 0 ∧ ((1 : ℤ) : ZMod 4) = 1
  norm_num
end EtaleNilControl
