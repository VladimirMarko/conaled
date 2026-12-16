import SquareKit.FiniteFrontier

/-! Finite closure with explicit evidence attached to keys. -/
namespace SquareKit.FiniteGeneration.Frontier

set_option autoImplicit false
set_option warningAsError true

variable {X : Type} {P : Type*} [DecidableEq X]
variable (step : List (X × P) → List (X × P))

/-- One payload per new key. Stopping at fuel zero gives only a candidate.
Use `settled` for the bound guaranteeing closure and `saturate_ind` for the
invariant on every payload. -/
def saturate : Nat → List (X × P) → List (X × P)
  | 0, xs => xs
  | n+1, xs =>
    let ys := fresh (keys xs) (step xs)
    if ys.isEmpty then xs else saturate n (xs ++ ys)

theorem saturate_ind (Q : X × P → Prop)
    (h : ∀ xs, (∀ x ∈ xs, Q x) → ∀ x ∈ step xs, Q x)
    (n : Nat) (xs : List (X × P)) (hx : ∀ x ∈ xs, Q x) :
    ∀ x ∈ saturate step n xs, Q x := by
  induction n generalizing xs with
  | zero => exact hx
  | succ n ih =>
    rw [saturate]
    split
    · exact hx
    apply ih
    intro x mem
    exact (List.mem_append.mp mem).elim (hx x) fun m => h xs hx x (retained _ _ m)

theorem settled [Fintype X] (n : Nat) (xs : List (X × P))
    (bound : Fintype.card X < (keys xs).toFinset.card + n) :
    let ys := saturate step n xs
    xs ⊆ ys ∧ keys (step ys) ⊆ keys ys := by
  induction n generalizing xs with
  | zero =>
    have := Finset.card_le_univ (keys xs).toFinset
    omega
  | succ n ih =>
    dsimp only
    rw [saturate]
    split
    next h =>
      refine ⟨List.Subset.refl _, ?_⟩
      intro x hx
      have hc := (covers (keys xs) (step xs) x).mpr (List.mem_append.mpr (.inr hx))
      rw [List.isEmpty_iff.mp h] at hc
      simpa [keys] using hc
    next h =>
      let ys := fresh (keys xs) (step xs)
      have lt : (keys xs).toFinset.card < (keys (xs ++ ys)).toFinset.card := by
        apply Finset.card_lt_card
        constructor
        · simp [Finset.subset_iff, keys]
          exact fun _ y hy => Or.inl ⟨y,hy⟩
        · intro sub
          obtain ⟨r,mem⟩ := List.exists_mem_of_ne_nil ys (show ys ≠ [] from
            fun e => h (List.isEmpty_iff.mpr e))
          exact unseen _ _ mem (List.mem_toFinset.mp (sub (List.mem_toFinset.mpr
            (List.mem_map.mpr ⟨r,List.mem_append.mpr (.inr mem),rfl⟩))))
      have g := ih (xs ++ ys) (by omega)
      exact ⟨List.Subset.trans (List.subset_append_left _ _) g.1,g.2⟩

end SquareKit.FiniteGeneration.Frontier
