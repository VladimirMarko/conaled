import Reference

namespace PulseReference
open PrefixTrial LanguageWitnesses LanguageDerivatives

theorem token_zero {w : Bits} (p : T w) : true ∉ w := by
  change epsilon w ⊕ atom false w at p
  rcases p with ⟨⟨rfl⟩⟩ | ⟨⟨rfl⟩⟩ <;> simp

theorem only_zero {w : Bits} (p : U w) : true ∉ w := by
  change Concat (Star T) T w at p
  rcases p with ⟨_,_,rfl,⟨xs,rfl⟩,q⟩
  intro h
  rcases List.mem_append.mp h with l|r
  · obtain ⟨⟨u,t⟩,_,e⟩ := List.mem_flatMap.mp l
    exact token_zero t e
  · exact token_zero q r

/-- There is no way to tell these implementations apart by querying
the parser, even with arbitrarily many chunks and arbitrary budgets. -/
theorem zero_step {M : Type} (pick : M → Bool) (f g : M → Bool → M)
    (same : ∀ m, f m false = g m false) (start : M) :
    decideWord pick f start = decideWord pick g start := by
  have run (w : Bits) (h : true ∉ w) (m : M) : w.foldl f m = w.foldl g m := by
    induction w generalizing m with
    | nil => rfl
    | cons b w ih =>
      cases b
      · simpa only [List.foldl_cons,same] using ih (fun a => h (List.mem_cons_of_mem _ a)) (g m false)
      · exact False.elim (h (by simp))
  funext w
  unfold decideWord
  cases (compileProofParser sequence).parse w with
  | no h => rfl
  | yes p => rw [run w (only_zero p)]

def ignoreOne (q : Nat) (b : Bool) := if b then q else (q + 1) % 3

private theorem reset_diff : ignoreOne 1 true ≠ next 1 true := by decide

theorem same_decisions : decideWord (fun q => q == 1) ignoreOne 0 = intended :=
  (zero_step _ ignoreOne next (fun _ => rfl) 0).trans
    (agreement _ _ _ Eq rfl (by rintro _ _ rfl b; rfl) (by rintro _ _ rfl; rfl))

end PulseReference
