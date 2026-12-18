import SquareKit.PartialLoop
import Examples.IndexedPartialComputation

namespace Examples.CompiledCountdown
open PartialLoop IndexedPartialComputation SelectedFixedPoint
abbrev Registers := Nat × List Nat
abbrev Output (n : Nat) := Fin (n+1) × List Nat

def encode {n k} (c : Cert n k) : Output n := (c.value, c.steps)

def body (e : Bool) (n : Nat) : Body Registers (Output n) Registers :=
  .branch (fun x => if e then .inl x else .inr x)
    (.branch (fun (k,acc) => match k with
      | 0 => Sum.inl acc
      | i+1 => Sum.inr (i, (i+1)::acc))
      (.done fun acc => (⟨n,Nat.lt_succ_self n⟩, (0::acc).reverse))
      (.jump id))
    (.jump id)

example : run (body true 4) 2 (.inr (2,[])) = .inr (0,[1,2]) := rfl
example : run (body true 4) 3 (.inr (2,[])) = .inl (⟨4, by decide⟩,[2,1,0]) := rfl

theorem disabled (n fuel : Nat) (x : Registers) :
    run (body false n) fuel (.inr x) = .inr x := by
  induction fuel with
  | zero => rfl
  | succ m ih => rw [tick]; exact ih

theorem enabled (n k fuel : Nat) (acc : List Nat) (y : Output n) :
    run (body true n) fuel (.inr (k,acc)) = .inl y ↔
      k < fuel ∧ (⟨n,Nat.lt_succ_self n⟩,acc.reverse ++ trace k) = y := by
  induction fuel generalizing k acc with
  | zero => simp [run]
  | succ m ih =>
    rw [tick]
    cases k with
    | zero =>
      change run (body true n) m (.inl (⟨n,Nat.lt_succ_self n⟩,(0::acc).reverse)) = _ ↔ _
      simp [trace]
    | succ k =>
      change run (body true n) m (.inr (k,(k+1)::acc)) = _ ↔ _
      rw [ih]
      simp [trace]

/-- The target constructs an ordinary data pair. The proof connects both fields
to the selected dependent certificate, for every possible returned pair. -/
theorem bounded_delivery {Γ : Type} (e : Γ → Bool) (size : Γ → Nat)
    (γ : Γ) (k fuel : Nat) (y : Output (size γ)) :
    run (body (e γ) (size γ)) fuel (.inr (k,[])) = .inl y ↔
      y ∈ Part.map encode (approximants (functional e size) fuel γ k) := by
  rw [approximants_eq_bounded]
  cases he : e γ
  · simp [disabled, bounded, he]
  · rw [enabled]
    simp only [bounded, he, true_and]
    by_cases h : k < fuel <;> simp [h, encode, certificate, eq_comm]

theorem delivery {Γ : Type} (e : Γ → Bool) (size : Γ → Nat)
    (γ : Γ) (k : Nat) (y : Output (size γ)) :
    y ∈ Part.map encode (solution (functional e size) γ k) ↔
      ∃ fuel, run (body (e γ) (size γ)) fuel (.inr (k,[])) = .inl y := by
  rw [solution_eq_meaning]
  cases he : e γ
  · simp [disabled, meaning, he]
  · simp only [enabled, meaning, he, ↓reduceIte, Part.map_some, Part.mem_some_iff]
    constructor
    · rintro rfl
      exact ⟨k+1, Nat.lt_succ_self _, rfl⟩
    · rintro ⟨_,_,rfl⟩
      rfl

theorem selected_output {Γ : Type} (e : Γ → Bool) (size : Γ → Nat)
    (γ : Γ) (k : Nat) (y : Output (size γ)) :
    y ∈ solution (operator (denote (body (e γ) (size γ)))) (k,[]) ↔
      y ∈ Part.map encode (solution (functional e size) γ k) := by
  rw [adequate, delivery]

/-- A supplied rank makes this ordinary loop total at every input. -/
theorem ranked {S : Type} (stop : S → Bool) (step : S → S) (rank : S → Nat)
    (h : ∀ x, stop x = false → rank (step x) < rank x) (s : S) :
    ∃ n, run (untilBody stop step) n (.inr s) =
      .inl (Iteration.runUntil stop step rank h s) :=
  (adequate _ _ _).mp (until_mem (Iteration.runUntil_spec stop step rank h s))

end Examples.CompiledCountdown
