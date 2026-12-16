module

public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.Data.Set.Card

/-! # Single replacements in an arbitrary family of bases -/

public section

set_option autoImplicit false
set_option warningAsError true
open Set
namespace Applications.Matroid
variable {E : Type*}

/-- Both endpoints and every intermediate set must belong to the family.
These paths connect bases, whereas matroid components group ground elements. -/
inductive BasisPath (P : Set E → Prop) (B : Set E) : Set E → Prop
  | refl (hb : P B) : BasisPath P B B
  | step {C : Set E} (path : BasisPath P B C) (x y : E) (hx : x ∈ C) (hy : y ∉ C)
      (hn : P (insert y (C \ {x}))) : BasisPath P B (insert y (C \ {x}))

namespace BasisPath
variable {P Q : Set E → Prop} {B C D : Set E}

theorem finish (h : BasisPath P B D) : P D := by
  cases h with
  | refl hb => exact hb
  | step _ _ _ _ _ hn => exact hn

theorem trans (h : BasisPath P B C) (g : BasisPath P C D) : BasisPath P B D := by
  induction g with
  | refl => exact h
  | step _ x y hx hy hn ih => exact ih.step x y hx hy hn

theorem symm (h : BasisPath P B D) : BasisPath P D B := by
  induction h with
  | refl hb => exact .refl hb
  | @step C path x y hx hy hn ih =>
    have hr : insert x (insert y (C \ {x}) \ {y}) = C := by
      rw [insert_sdiff_self_of_notMem (fun h ↦ hy h.1), insert_sdiff_self_of_mem hx]
    have rev := (refl hn).step y x (mem_insert _ _) (by simp [ne_of_mem_of_not_mem hx hy])
      (by rw [hr]; exact path.finish)
    rw [hr] at rev
    exact rev.trans ih

theorem mono (h : BasisPath P B D) (hle : ∀ S, P S → Q S) : BasisPath Q B D := by
  induction h with
  | refl hb => exact .refl (hle _ hb)
  | step _ x y hx hy hn ih => exact ih.step x y hx hy (hle _ hn)

/-- Exchange decreases the number of elements outside the target. Only the
starting basis needs to be known finite. -/
theorem of_exchange {B D : Set E} (ex : _root_.Matroid.ExchangeProperty P)
    (hb : P B) (hd : P D) (hf : B.Finite) : BasisPath P B D := by
  by_cases h : B ⊆ D
  · rw [ex.antichain hb hd h]
    exact .refl hd
  obtain ⟨x, hx, hxD⟩ := not_subset.mp h
  obtain ⟨y, ⟨hyD, hy⟩, he⟩ := ex B D hb hd x ⟨hx, hxD⟩
  have hlt : (insert y (B \ {x}) \ D) ⊂ B \ D := by
    rw [insert_sdiff_of_mem _ hyD]
    exact ⟨fun _ hz ↦ ⟨hz.1.1, hz.2⟩, fun hs ↦ (hs ⟨hx, hxD⟩).1.2 rfl⟩
  exact ((refl hb).step x y hx hy he).trans (of_exchange ex he hd (hf.sdiff.insert _))
termination_by (B \ D).ncard
decreasing_by exact ncard_lt_ncard hlt hf.sdiff

end BasisPath
end Applications.Matroid
