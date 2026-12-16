import Mathlib.Data.Fintype.EquivFin

/-! Combine local witnesses with a near-unanimity operation, charging depth. -/
namespace SquareKit.LocalAgreement
set_option autoImplicit false
set_option warningAsError true

universe u v w
variable {X : Type u} {C : Type v} {T : Type w} {k q n : Nat}

def Near (m : (Fin (k+1) → C) → C) :=
  ∀ (v : Fin (k+1) → C) (x : C) (i : Fin (k+1)), (∀ j, j ≠ i → v j = x) → m v = x

theorem glue (hk : 1 ≤ k) (m : (Fin (k+1) → C) → C) (near : Near m)
    (read : T → X → C) (fits : Nat → T → Prop)
    (combine : (Fin (k+1) → T) → T)
    (action : ∀ ts x, read (combine ts) x = m fun i => read (ts i) x)
    (cost : ∀ d ts, (∀ i, fits d (ts i)) → fits (d+q) (combine ts))
    (target : X → C) (s : Finset X) (hs : s.Nonempty)
    (small : ∀ r ⊆ s, r.Nonempty → r.card ≤ k →
      ∃ t, fits n t ∧ ∀ x ∈ r, read t x = target x) :
    ∃ t, fits (n + q * (s.card - k)) t ∧ ∀ x ∈ s, read t x = target x := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : s.card ≤ k
    · simpa [Nat.sub_eq_zero_of_le h] using small s (Finset.Subset.refl _) hs h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin (k+1)) ≤ Fintype.card s by simp; omega)
    have dropRow (i : Fin (k+1)) := Finset.erase_ssubset (e i).property
    have aux (i : Fin (k+1)) : ∃ t, fits (n + q * (s.card - 1 - k)) t ∧
        ∀ x ∈ s.erase (e i).val, read t x = target x := by
      have g := ih _ (dropRow i)
      rw [Finset.card_erase_of_mem (e i).property] at g
      apply g
      · rw [← Finset.card_pos, Finset.card_erase_of_mem (e i).property]
        omega
      exact fun r sub => small r (sub.trans (Finset.erase_subset _ _))
    choose ts hfit eq using aux
    refine ⟨combine ts,?_,?_⟩
    · rw [show s.card - k = s.card - 1 - k + 1 by omega, Nat.mul_succ, ← Nat.add_assoc]
      exact cost _ _ hfit
    intro x hx
    rw [action]
    by_cases ex : ∃ i, (e i).val = x
    · obtain ⟨i,rfl⟩ := ex
      exact near _ _ i fun j ne => eq j _ (Finset.mem_erase.mpr
        ⟨fun bad => ne (e.injective (Subtype.ext bad.symm)),hx⟩)
    exact near _ _ 0 fun j _ => eq j _ (Finset.mem_erase.mpr
      ⟨fun bad => ex ⟨j,bad.symm⟩,hx⟩)

end SquareKit.LocalAgreement
