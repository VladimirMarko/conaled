import Extract

/-! Existence of a successful clue in Prop leaves the search procedure open. -/

namespace Cut
open FreeMagma Identities FactorModel

def CanProduce (X : Type) : Prop :=
  ∀ p q : FreeMagma X, ¬ Valid p q → ∃ c e, produce p q c = some e

theorem find_clue (s t : List X) (f : X → Bool) (h : s.map f ≠ t.map f) :
    ∃ c g, propose s t c = some g := by
  by_cases len : s.length = t.length
  · suffices ∃ i, ∃ x y, s[i]? = some x ∧ t[i]? = some y ∧ f x ≠ f y by
      obtain ⟨i, x, y, a, b, d⟩ := this
      exact ⟨.position i f, f, by rw [propose, a, b]; exact ite_eq_right d⟩
    induction s generalizing t with
    | nil =>
      cases t
      · exact (h rfl).elim
      · exact (Nat.noConfusion len)
    | cons x s ih =>
      cases t with
      | nil => exact (Nat.noConfusion len)
      | cons y t =>
        by_cases d : f x = f y
        · obtain ⟨i, u, v, a, b, e⟩ := ih t (fun e => h (congrArg₂ List.cons d e)) (Nat.succ.inj len)
          exact ⟨i+1, u, v, a, b, e⟩
        · exact ⟨0, x, y, rfl, rfl, d⟩
  · exact ⟨.length, fun _ => false, by rw [propose]; exact ite_eq_right len⟩

theorem canProduce_iff : CanProduce X ↔ Positive X := by
  constructor
  · intro can p q ne
    obtain ⟨_, _, h⟩ := can p q ne
    exact (check_sound (produce_sound h)).1
  · intro pos p q ne
    obtain ⟨a, b⟩ := necessary pos
    obtain ⟨f, h⟩ := observe_lists a b (word p) (word q)
      (fun e => ne ((criterion _ _).mpr (spell_injective e)))
    obtain ⟨c, g, e⟩ := find_clue _ _ _ h
    exact ⟨c, ⟨g, (word p).map g⟩, by simp [produce, e]⟩

#print axioms find_clue
#print axioms canProduce_iff
end Cut
