import SquareKit.PartialLoop

/-! Amortized refinement of compiled tail calls. One physical transition
represents zero or one logical transitions. A pending run spends its whole
budget. A completed run may leave fuel unused. -/
namespace PartialLoop
open SelectedFixedPoint
variable {S T U A : Type} {a : Body S A S} {b : Body T A T} {c : Body U A U}
  {f : T → S} {g : U → T} {φ : T → Nat} {ψ : U → Nat} {k l : Nat}

/-- Project an observation at physical time n, retaining the credit of
the suspended implementation for its next invocation. -/
def Accounts (a : Body S A S) (f : T → S) (φ : T → Nat) (k : Nat)
    (t : T) (n : Nat) (z : A ⊕ T) : Prop :=
  ∃ m ≤ n, Sum.map id f z = run a m (.inr (f t)) ∧
    ∀ u, z = .inr u → n + φ u ≤ φ t + k * m

def BoundedRefinement (b : Body T A T) (a : Body S A S) (f : T → S)
    (φ : T → Nat) (k : Nat) : Prop :=
  ∀ t n, Accounts a f φ k t n (run b n (.inr t))

namespace BoundedRefinement

theorem of_step (h : ∀ t, Accounts a f φ k t 1 (denote b t)) :
    BoundedRefinement b a f φ k := by
  intro t n
  induction n generalizing t with
  | zero => exact ⟨0, le_rfl, rfl, by simp [run]⟩
  | succ n ih =>
    rw [tick]
    obtain ⟨i, hi, e, cost⟩ := h t
    cases hx : denote b t with
    | inl x =>
      rw [delivered]
      exact ⟨i, by omega, hx ▸ e, by simp⟩
    | inr v =>
      rw [hx] at e
      obtain ⟨j, hj, e', cost'⟩ := ih v
      refine ⟨j+i, by omega, ?_, ?_⟩
      · rw [run, run, Function.iterate_add_apply]
        exact e'.trans (congrArg (run a j) e)
      · intro u hu
        have := cost v hx
        have := cost' u hu
        rw [Nat.mul_add]
        omega

theorem comp (outer : BoundedRefinement c b g ψ l)
    (inner : BoundedRefinement b a f φ k) :
    BoundedRefinement c a (f ∘ g) (fun u => ψ u + l * φ (g u)) (l*k) := by
  intro u n
  obtain ⟨i, hi, e, cost⟩ := outer u n
  obtain ⟨j, hj, e', cost'⟩ := inner (g u) i
  refine ⟨j, hj.trans hi, ?_, ?_⟩
  · rw [Function.comp_apply, ← e', ← e]
    cases run c n (.inr u) <;> rfl
  · intro v hv
    have h := cost v hv
    have h' := Nat.mul_le_mul_left l (cost' (g v) (by rw [← e, hv]; rfl))
    rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc] at h'
    dsimp only
    omega

theorem sessions (h : BoundedRefinement b a f φ k) (t : T) (ns : List Nat) :
    Accounts a f φ k t ns.sum
      (ns.foldl (fun z n => run b n z) (.inr t)) := by
  rw [cuts]
  exact h t _

/-- A pending run cannot stutter forever. -/
theorem progress (h : BoundedRefinement b a f φ k) (t u : T) (n : Nat)
    (pending : run b n (.inr t) = .inr u) (long : φ t < n) :
    ∃ m ≤ n, 0 < m ∧ run a m (.inr (f t)) = .inr (f u) := by
  obtain ⟨m, hm, e, cost⟩ := h t n
  rw [pending] at e
  refine ⟨m, hm, ?_, e.symm⟩
  have := cost u pending
  cases m with
  | zero => simp at this; omega
  | succ => omega

theorem deadline (h : BoundedRefinement b a f φ k) (rate : 0 < k)
    (t : T) (n : Nat) (x : A) (done : run a n (.inr (f t)) = .inl x) :
    run b (φ t + k*n) (.inr t) = .inl x := by
  obtain ⟨m, _, e, cost⟩ := h t (φ t + k*n)
  have extend : ∀ j, run a (j+n) (.inr (f t)) = .inl x := by
    intro j
    rw [run, Function.iterate_add_apply]
    exact (congrArg (run a j) done).trans (delivered a j x)
  cases hz : run b (φ t + k*n) (.inr t) with
  | inr u =>
    have hc := cost u hz
    have hn : n ≤ m := by
      by_contra! lt
      have := Nat.mul_lt_mul_of_pos_left lt rate
      omega
    rw [hz, ← Nat.sub_add_cancel hn, extend] at e
    cases e
  | inl y =>
    rw [hz] at e
    have eq := extend m
    rw [Nat.add_comm, run, Function.iterate_add_apply] at eq
    exact congrArg Sum.inl (Sum.inl.inj (((delivered a n y).symm.trans (congrArg (run a n) e)).trans eq))

theorem selected (h : BoundedRefinement b a f φ k) (rate : 0 < k) (t : T) (x : A) :
    x ∈ solution (operator (denote b)) t ↔ x ∈ solution (operator (denote a)) (f t) := by
  rw [adequate, adequate]
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨m, _, e, _⟩ := h t n
    rw [hn] at e
    exact ⟨m, e.symm⟩
  · rintro ⟨n, hn⟩
    exact ⟨_, h.deadline rate t n x hn⟩

end BoundedRefinement
end PartialLoop
