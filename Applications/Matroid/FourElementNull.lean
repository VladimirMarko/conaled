import Applications.Matroid.ShortPairing
import Mathlib.FieldTheory.Finite.GaloisField

/-! # Short generation over a field with four elements -/
set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.Coefficients.ShortNull
open Multiset
variable {K : Type*} [Field K] [CharP K 2]

/-- Among four nonzero entries two coincide, hence cancel. Iterating
leaves at most three nonzero entries. -/
theorem generated_of_card_four (hc : Nat.card K = 4) (s : Multiset K)
    (h : IsNull s) : Generated s := by
  classical
  let _ : Finite K := Nat.finite_of_card_ne_zero (by rw [hc]; decide)
  let _ : Fintype K := Fintype.ofFinite K
  induction s using Multiset.strongInductionOn with
  | _ s ih =>
    by_cases hz : 0 ∈ s
    · obtain ⟨t,rfl⟩ := exists_cons_of_mem hz
      rw [Generated.zero_cons]
      exact ih _ (lt_cons_self _ _) (by simpa [ring_null_iff] using h)
    by_cases hs : s.card ≤ 3
    · exact .short h ((countP_le_card _ _).trans hs)
    have hn : ¬ s.Nodup := by
      intro hd
      have hl : s.toFinset ⊆ Finset.univ.erase 0 := by
        intro x hx
        exact Finset.mem_erase.mpr ⟨fun he ↦ hz (he ▸ mem_toFinset.mp hx),Finset.mem_univ _⟩
      have he := Finset.card_le_card hl
      rw [toFinset_card_of_nodup hd,Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ,← Nat.card_eq_fintype_card,hc] at he
      exact hs he
    rw [nodup_iff_ne_cons_cons] at hn
    push Not at hn
    obtain ⟨x,t,rfl⟩ := hn
    have ht : IsNull t := by
      simpa [ring_null_iff,← add_assoc,CharTwo.add_self_eq_zero] using h
    simpa only [cons_add,zero_add] using Generated.add (generated_pair (CharTwo.add_self_eq_zero x))
      (ih t ((lt_cons_self _ _).trans (lt_cons_self _ _)) ht)

noncomputable def ofCardFour (hc : Nat.card K = 4) : Hom K (ShortNull K) where
  toMonoidWithZeroHom := MonoidWithZeroHom.id K
  map_null {s} h := (Multiset.map_id (α := K) s).symm ▸ generated_of_card_four hc s h

end Applications.Matroid.Coefficients.ShortNull
