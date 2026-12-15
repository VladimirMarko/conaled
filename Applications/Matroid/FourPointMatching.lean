import Applications.Matroid.FourPointSubstitution

/-! # The action of the four labels on the three perfect matchings -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FourPoint
open Equiv

/-- Each matching is its fixed-point-free partner involution, in order 03|12, 01|23, 02|13. -/
def matching : Fin 3 → Perm (Fin 4) :=
  ![swap 0 3 * swap 1 2, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3]

theorem matching_injective : Function.Injective matching := by
  intro i j
  revert i j
  decide

theorem adjacent_induction {P : Perm (Fin 4) → Prop} (p : Perm (Fin 4))
    (one : P 1) (adj : ∀ i : Fin 3, P (swap i.castSucc i.succ))
    (mul : ∀ a b, P a → P b → P (a*b)) : P p := by
  have hp : p ∈ Submonoid.closure (Set.range fun i : Fin 3 ↦ swap i.castSucc i.succ) := by
    rw [Perm.mclosure_swap_castSucc_succ]
    trivial
  exact Submonoid.closure_induction (motive := fun x _ ↦ P x)
    (by rintro _ ⟨i,rfl⟩; exact adj i) one (fun a b _ _ ↦ mul a b) hp

def adjacentImage : Fin 3 → Perm (Fin 3) :=
  ![reciprocal, swap 1 2, reciprocal]

private theorem intertwine (p : Perm (Fin 4)) :
    ∃ σ : Perm (Fin 3), ∀ i, p * matching i = matching (σ i) * p := by
  induction p using adjacent_induction with
  | one => exact ⟨1, by simp⟩
  | adj i =>
    refine ⟨adjacentImage i, ?_⟩
    revert i
    decide
  | mul a b ha hb =>
    obtain ⟨σ,hσ⟩ := ha
    obtain ⟨τ,hτ⟩ := hb
    exact ⟨σ*τ, fun i ↦ by rw [mul_assoc, hτ, ← mul_assoc, hσ, mul_assoc, Perm.mul_apply]⟩

private theorem unique_image (p : Perm (Fin 4)) {σ τ : Perm (Fin 3)}
    (h : ∀ i, p * matching i = matching (σ i) * p)
    (k : ∀ i, p * matching i = matching (τ i) * p) : σ = τ :=
  Perm.ext fun i ↦ matching_injective (mul_right_cancel ((h i).symm.trans (k i)))

def matchingHom : Perm (Fin 4) →* Perm (Fin 3) where
  toFun p := (intertwine p).choose
  map_one' := unique_image 1 (intertwine 1).choose_spec (by simp)
  map_mul' a b := unique_image (a*b) (intertwine _).choose_spec fun i ↦ by
    rw [mul_assoc, (intertwine b).choose_spec, ← mul_assoc,
      (intertwine a).choose_spec, mul_assoc, Perm.mul_apply]

theorem matching_mul (p : Perm (Fin 4)) (i : Fin 3) :
    p * matching i = matching (matchingHom p i) * p := (intertwine p).choose_spec i

theorem matchingHom_adjacent (i : Fin 3) :
    matchingHom (swap i.castSucc i.succ) = adjacentImage i := by
  apply unique_image _ (matching_mul _)
  revert i
  decide

theorem matchingHom_surjective : Function.Surjective matchingHom := by
  intro σ
  have h : σ ∈ Submonoid.closure (Set.range fun i : Fin 2 ↦ swap i.castSucc i.succ) := by
    rw [Perm.mclosure_swap_castSucc_succ]
    trivial
  refine Submonoid.closure_induction (motive := fun τ _ ↦ ∃ p, matchingHom p = τ)
    ?_ ⟨1, map_one _⟩ ?_ h
  · rintro _ ⟨i,rfl⟩
    fin_cases i
    · refine ⟨swap 0 2, unique_image _ (matching_mul _) ?_⟩
      decide
    · refine ⟨swap 1 2, unique_image _ (matching_mul _) ?_⟩
      decide
  · rintro a b _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
    exact ⟨p*q, map_mul _ _ _⟩

theorem matchingHom_matching (i : Fin 3) : matchingHom (matching i) = 1 := by
  apply unique_image _ (matching_mul _)
  revert i
  decide

private theorem kernel_ext {p q : Perm (Fin 4)} (hp : matchingHom p = 1)
    (hq : matchingHom q = 1) (h : p 0 = q 0) : p = q := by
  have he (i : Fin 3) : p (matching i 0) = q (matching i 0) := by
    rw [← Perm.mul_apply, matching_mul, hp, Perm.mul_apply, h,
      ← Perm.mul_apply q, matching_mul, hq]
    rfl
  apply Perm.ext
  intro j
  fin_cases j
  · exact h
  · exact he 1
  · exact he 2
  · exact he 0

theorem mem_matchingHom_ker (p : Perm (Fin 4)) :
    p ∈ matchingHom.ker ↔ p = 1 ∨ ∃ i, p = matching i := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro hp
    by_cases h : p 0 = 0
    · exact Or.inl (kernel_ext hp (map_one _) h)
    have he : ∀ x : Fin 4, x ≠ 0 → ∃ i, x = matching i 0 := by decide
    obtain ⟨i,hi⟩ := he _ h
    exact Or.inr ⟨i, kernel_ext hp (matchingHom_matching _) hi⟩
  · rintro (rfl | ⟨i,rfl⟩)
    · exact map_one _
    · exact matchingHom_matching _

end Applications.Matroid.FourPoint
